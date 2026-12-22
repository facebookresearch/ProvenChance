#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Compare the compiled Lean RFC 8439 block and stream with OpenSSL."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile
import time

from verification import ENV, ROOT, checked, process, require, sha256, source_fingerprint


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/research-native/chacha.json")
    args = parser.parse_args()
    start = time.monotonic()
    fingerprint = source_fingerprint()
    reference = checked(["openssl", "version"]).stdout.strip()
    modules = ["Stochastic.Randomness.ChaCha20.Specification",
               "Stochastic.Randomness.ChaCha20.Expansion", "StochasticTests.ChaCha20"]
    checked(["lake", "build", *["+" + module + ":c" for module in modules]], timeout=1800)
    fixtures = hashlib.sha256()
    rng = random.Random(0x843936)
    with tempfile.TemporaryDirectory(prefix="chacha-native-", dir=ROOT / ".lake") as folder:
        work = Path(folder)
        lean_source = work / "NativeVectors.lean"
        lean_source.write_text("-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.\nmodule\n"
            "public import StochasticTests.ChaCha20\n"
            "@[expose] public section\n"
            "def main (args : List String) : IO UInt32 := StochasticTests.ChaCha20.run args\n")
        c_source, binary = work / "NativeVectors.c", work / "native_vectors"
        # These roots import only Std and the three owned modules built above.
        # Lean supplies its pinned SDK modules through its own search path.
        compiler_environment = dict(ENV, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
        compiled = process(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
            "-R", str(work), "-c", str(c_source), str(lean_source)],
            timeout=120, env=compiler_environment)
        require(compiled.returncode == 0, "native Lean compilation failed:\n" + compiled.stderr)
        c_modules = [ROOT / ".lake/build/ir" / Path(*module.split(".")).with_suffix(".c")
                     for module in modules]
        linked = process(["leanc", "-O2", "-o", str(binary), str(c_source),
            *map(str, c_modules)], timeout=300, env=compiler_environment)
        require(linked.returncode == 0, "native linking failed:\n" + linked.stderr)

        def run(mode: str, key: list[int], nonce: list[int], final: int) -> list[int]:
            result = subprocess.run([str(binary), mode, *map(str, key + nonce + [final])],
                                    capture_output=True, text=True, check=True, timeout=30)
            fields = result.stdout.strip()
            return [int(field) for field in fields.split(",")] if fields else []

        cases = [([0] * 8, [0] * 3, 0),
                 ([2**32 - 1] * 8, [2**32 - 1] * 3, 2**32 - 1)]
        cases += [([rng.getrandbits(32) for _ in range(8)],
                   [rng.getrandbits(32) for _ in range(3)], rng.getrandbits(32))
                  for _ in range(126)]
        for key, nonce, counter in cases:
            expected = subprocess.run(["openssl", "enc", "-chacha20", "-K",
                struct.pack("<8I", *key).hex(), "-iv", struct.pack("<4I", counter, *nonce).hex()],
                input=bytes(64), capture_output=True, check=True, timeout=30).stdout
            require(run("block", key, nonce, counter) == list(struct.unpack("<16I", expected)),
                    "native RFC block differs from OpenSSL")
            fixtures.update(struct.pack("<12I", *(key + nonce + [counter])) + expected)

        lengths = [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 128, 4096]
        for n in lengths:
            key = [rng.getrandbits(32) for _ in range(8)]
            nonce = [rng.getrandbits(32) for _ in range(3)]
            expected = subprocess.run(["openssl", "enc", "-chacha20", "-K",
                struct.pack("<8I", *key).hex(), "-iv", struct.pack("<4I", 0, *nonce).hex()],
                input=bytes(8 * n), capture_output=True, check=True, timeout=30).stdout
            require(run("expand", key, nonce, n) == list(struct.unpack("<" + "Q" * n, expected)),
                    "cached little-endian UInt64 expansion differs from OpenSSL")
            fixtures.update(struct.pack("<12I", *(key + nonce + [n])) + expected)

        invalid = [[], ["block"], ["other", *["0"] * 12],
                   ["block", str(2**32), *["0"] * 11],
                   ["expand", *["0"] * 11, "4097"]]
        for arguments in invalid:
            result = subprocess.run([str(binary), *arguments], capture_output=True, text=True, timeout=30)
            require(result.returncode == 2 and not result.stdout,
                    "invalid vector input did not fail explicitly")
        binary_digest = sha256(binary)
    require(source_fingerprint() == fingerprint, "source changed during native vector verification")
    record = {"schema_version": 1, "status": "passed", "source_fingerprint": fingerprint,
              "reference": reference, "block_cases": len(cases), "expansion_word_lengths": lengths,
              "invalid_input_cases": len(invalid), "test_fixtures_sha256": fixtures.hexdigest(),
              "binary_sha256": binary_digest, "elapsed_seconds": time.monotonic() - start,
              "scope": "Compiled Lean RFC block, cached expansion and little-endian packing. "
                       "This is execution validation, not a cryptographic security proof."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(f"CHACHA NATIVE PASS: {len(cases)} blocks, {len(lengths)} streams, {len(invalid)} rejections")


if __name__ == "__main__":
    main()
