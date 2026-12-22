#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Check the actual Laplace release, sealed JSON contract and failure behavior."""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import struct
import subprocess
import tempfile
import time

from schema import validate
from verification import ROOT, require, sha256, source_fingerprint


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", type=Path, default=ROOT / ".lake/build/bin/provenchance")
    parser.add_argument("--core", action="store_true", help="test the separately compiled identical command core")
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/research-native/privacy-cli.json")
    args = parser.parse_args()
    program = args.program.resolve()
    require(program.is_file(), "build the native command before running this check")
    fingerprint, binary_digest = source_fingerprint(), sha256(program)
    start = time.monotonic()
    prefix = [str(program)] + ([] if args.core else ["dp-laplace"])
    cases = [(1, "1", "0.3141592653589793238462643383279502884197\n"),
             (4, "0.5", "-10\n0.5\n42\n0.25\n"),
             (4, "2.75", "0\n0.5\n1\n0.5\n"),
             (4, "64", "0\n0.5\n1\n0.5\n"),
             (4, "1e-400", "-1e300\n1e300\n0.25\n0.75\n"),
             (4096, "1", "0.25\n" * 4096)]
    with tempfile.TemporaryDirectory(prefix="privacy-cli-", dir=ROOT / ".lake") as folder:
        work = Path(folder)
        dataset = work / "private.txt"

        def run(arguments: list[str]) -> subprocess.CompletedProcess:
            return subprocess.run(prefix + arguments, capture_output=True, text=True, timeout=180)

        for size, epsilon_text, contents in cases:
            dataset.write_text(contents)
            result = run([str(dataset), "--size", str(size), "--epsilon", epsilon_text, "--json"])
            require(result.returncode == 0 and not result.stderr, "valid native privacy release failed")
            report = json.loads(result.stdout)
            validate(report, "dp-laplace-output.schema.json")
            epsilon = Fraction(epsilon_text)
            require(report["public_size"] == size and Fraction(report["epsilon_exact"]) == epsilon,
                    "reported public parameters differ")
            require(Fraction(report["scale_exact"]) == 1 / (size * epsilon), "reported scale differs")
            require(Fraction(report["delta_bound_exact"]) == (1 + 3**math.ceil(epsilon)) / Fraction(2**128),
                    "reported numerical privacy budget is not the proved rational bound")
            bits = int(report["output_bits"])
            require(0 <= bits < 2**64, "invalid binary64 output pattern")
            output = struct.unpack("<d", struct.pack("<Q", bits))[0]
            require(not math.isnan(output), "total Laplace release returned NaN")
            require(report["output_finite"] is math.isfinite(output), "native finiteness flag differs from its bits")
            require(report["physical_source_law_proved"] is False, "physical source is incorrectly certified")
            require("3141592653589793238462643383279502884197" not in result.stdout,
                    "private record appeared in the public report")
            for changed in [{**report, "seed": "0"}, {**report, "physical_source_law_proved": True}]:
                try:
                    validate(changed, "dp-laplace-output.schema.json")
                except RuntimeError:
                    pass
                else:
                    raise RuntimeError("sealed privacy schema accepted an extra seed or false source claim")

        dataset.write_text("0\n0.5\n1\n0.5\n")
        rejected = [[str(dataset)], [str(dataset), "--size", "0"],
                    [str(dataset), "--size", "4097"], [str(dataset), "--size", "4", "--epsilon", "0"],
                    [str(dataset), "--size", "4", "--epsilon", "-1"],
                    [str(dataset), "--size", "4", "--epsilon", "65"],
                    [str(dataset), "--size", "4", "--epsilon", "nan"],
                    [str(dataset), "--size", "4", "--seed", "1"],
                    [str(dataset), "--size", "4", "--replay", "1"]]
        for arguments in rejected:
            result = run(arguments)
            require(result.returncode == 2 and not result.stdout, "invalid public mechanism was not rejected")
        wrong_size = run([str(dataset), "--size", "3", "--json"])
        require(wrong_size.returncode == 1 and not wrong_size.stdout and
                wrong_size.stderr.strip() == "dp-laplace could not release a result",
                "private size failure leaked diagnostics or emitted a release")
        dataset.write_text("PRIVATE_RECORD_SHOULD_NEVER_BE_REPORTED\n")
        invalid_data = run([str(dataset), "--size", "1", "--json"])
        require(invalid_data.returncode == 1 and not invalid_data.stdout and
                invalid_data.stderr.strip() == "dp-laplace could not release a result",
                "private parsing failure leaked diagnostics or emitted a release")
    require(source_fingerprint() == fingerprint and sha256(program) == binary_digest,
            "checked source or native program changed during validation")
    record = {"schema_version": 1, "status": "passed", "source_fingerprint": fingerprint,
              "binary_sha256": binary_digest, "command_scope": "native command core" if args.core else "full provenchance dispatcher",
              "valid_releases": len(cases), "public_parameter_rejections": len(rejected),
              "private_input_rejections": 2, "sealed_schema_negative_checks": 2 * len(cases),
              "elapsed_seconds": time.monotonic() - start,
              "scope": "Native behavior and exact report arithmetic; not a statistical test or physical entropy proof."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(f"PRIVACY CLI PASS: {len(cases)} releases, {len(rejected) + 2} rejections")


if __name__ == "__main__":
    main()
