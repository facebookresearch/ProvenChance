#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Exercise the CLI against an independent finite-word and exact arithmetic model."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import subprocess
import tempfile

from reference import MASK, bits, next_word, population, residue_statistics, seed_for_word, simulate
from schema import validate
from verification import ENV, ROOT, package_version, require


def cli_tests() -> int:
    executable = str(ROOT / ".lake/build/bin/provenchance")
    version = package_version()
    cases = 0

    def invoke(args: list[str], expected: int = 0, error: str = "") -> str:
        nonlocal cases
        result = subprocess.run([executable, *args], cwd=ROOT, env=ENV,
                                capture_output=True, text=True, timeout=30)
        require(result.returncode == expected,
                f"CLI {args}: expected exit {expected}, got {result.returncode}: {result.stderr}")
        require(error in result.stderr, f"CLI {args}: missing diagnostic {error!r}")
        if expected == 0:
            require(not result.stderr, f"successful CLI command wrote errors: {result.stderr}")
        cases += 1
        return result.stdout

    def unique_object(entries):
        result = dict(entries)
        require(len(result) == len(entries), "duplicate JSON report field")
        return result

    def compare(path: Path, values: list[Fraction], *, algorithm: str = "mean",
                backend: str = "certified", protocol: str = "finite-seed", samples: int = 20,
                seed: int = 42, initial: Fraction = Fraction(0),
                epsilon: Fraction | None = Fraction(1, 4), tolerance: Fraction | None = None,
                initial_text: str = "0", epsilon_text: str = "0.25", tolerance_text: str = "0.5",
                random_seed: bool = False) -> dict:
        args = [algorithm, str(path), "--samples", str(samples), "--seed", "random" if random_seed else str(seed),
                "--backend", backend, "--rng", protocol, "--json"]
        if algorithm == "sgd":
            args += ["--initial", initial_text]
        if tolerance is not None:
            args += ["--stop-within", tolerance_text]
        elif epsilon is not None:
            args += ["--epsilon", epsilon_text]
        result = json.loads(invoke(args), object_pairs_hook=unique_object)
        validate(result, "output.schema.json")
        if random_seed:
            require(type(result["seed"]) is str and result["seed"].isdigit(),
                    "entropy execution omitted a lossless replay seed")
            seed = int(result["seed"])
            require(0 <= seed <= MASK, "entropy seed escaped the UInt64 range")
        reference = simulate(values, samples=samples, seed=seed, algorithm=algorithm,
                             backend=backend, protocol=protocol, initial=initial, tolerance=tolerance)
        center, variance = population(values)
        weighted, weighted_variance, bias = residue_statistics(values)
        finite = protocol == "finite-seed"
        if not finite:
            bias = Fraction(0)
        seed_fallback = finite and reference["fallback"]
        sampling_fallback = not finite and reference["fallback"]
        status = ("seed_fallback" if seed_fallback else "sampling_fallback" if sampling_fallback else
                  "fixed" if tolerance is None else "stopped" if reference["halted"] else "timeout")
        require(result["schema_version"] == 3 and type(result["schema_version"]) is int
                and result["program_version"] == version and result["observations"] == len(values)
                and result["samples"] == samples and type(result["samples"]) is int
                and result["samples_used"] == reference["steps"] and type(result["samples_used"]) is int
                and result["seed"] == str(seed)
                and result["seed_source"] == ("system_entropy" if random_seed else "explicit_fixed_seed")
                and result["backend"] == backend and result["algorithm"] == algorithm
                and result["status"] == status,
                "CLI report metadata or retained update count disagrees with the execution")
        require(result["rng_protocol"] == ("finite_seed_v1" if finite else "splitmix64_rejection_v1")
                and result["probability_model"] == ("uniform_uint64_seed" if finite else "arbitrary_seed_law")
                and result["ensemble_bound_proved"] is finite
                and result["seed_fallback"] is seed_fallback
                and result["sampling_fallback"] is sampling_fallback
                and result["numerical_fallback"] is reference["numerical_fallback"]
                and result["probability_bound_target"] == ("reference_timeout" if tolerance is not None else "returned_value")
                and not any(key.startswith("ideal_") for key in result),
                "CLI confused the actual seed law, fallbacks, or probability event")
        if finite:
            require(("external assumption" if random_seed else "fixed seed is deterministic")
                    in result["probability_assumption"],
                    "report concealed the actual seed-source premise")
            for field, expected in (("residue_mean_exact", weighted),
                                    ("residue_variance_exact", weighted_variance), ("residue_bias_exact", bias)):
                require(type(result[field]) is str and Fraction(result[field]) == expected,
                        f"incorrect exact residue statistic: {field}")
        for field, expected in (("population_mean_exact", center), ("population_variance_exact", variance),
                                ("reference_estimate_exact", reference["reference"]),
                                ("returned_value_exact", reference["represented"]),
                                ("arithmetic_error_exact", reference["radius"]),
                                ("deterministic_deviation_exact", abs(reference["represented"] - center))):
            require(type(result[field]) is str and Fraction(result[field]) == expected,
                    f"incorrect seed-specific exact certificate: {field}")
        estimate = result["sample_mean" if algorithm == "mean" else "sgd_estimate"]
        require(type(estimate) is str, "estimate lost its lossless string representation")
        if reference["bits"] is None:
            require(result["result_encoding"] == "rational" and Fraction(estimate) == reference["reference"]
                    and "float_bits" not in result and "represented_float_exact" not in result,
                    "exact output fabricated a Float representation")
        else:
            require(result["result_encoding"] == "float64" and type(result["float_bits"]) is str
                    and int(result["float_bits"]) == reference["bits"]
                    and bits(float(estimate)) == reference["bits"]
                    and Fraction(result["represented_float_exact"]) == reference["represented"],
                    "native chronological arithmetic or Float rendering changed its IEEE bits")
        if tolerance is not None:
            expected_bound = (min(Fraction(1), weighted_variance / (samples * (tolerance - bias) ** 2))
                              if finite and bias < tolerance else Fraction(1))
            require(result["stopping_halted"] is reference["halted"]
                    and Fraction(result["timeout_probability_bound_exact"]) == expected_bound
                    and Fraction(result["stopping_tolerance_exact"]) == tolerance
                    and Fraction(result["returned_stopping_threshold_exact"]) == tolerance + reference["radius"]
                    and "deviation_probability_bound_exact" not in result,
                    "stopping report changed its exact decision or finite-seed timeout bound")
            if reference["halted"]:
                require(abs(reference["represented"] - center) < tolerance + reference["radius"],
                        "halted result violates its total numerical stopping guarantee")
        elif epsilon is not None:
            expected_bound = min(Fraction(1), weighted_variance / (samples * epsilon ** 2)) if finite else Fraction(1)
            require(Fraction(result["epsilon_exact"]) == epsilon
                    and Fraction(result["reference_deviation_threshold_exact"]) == epsilon + bias
                    and Fraction(result["deviation_threshold_exact"]) == epsilon + bias + reference["radius"]
                    and Fraction(result["deviation_probability_bound_exact"]) == expected_bound
                    and "timeout_probability_bound_exact" not in result,
                    "deviation report omitted residue bias, numerical error, or its actual-law bound")
        return result

    require("Usage:" in invoke(["--help"]) and "finite-seed" in invoke(["mean", "--help"]),
            "help omitted the executable sampling protocol")
    require(invoke(["--version"]).strip() == f"provenchance {version} (Lean 4.36.0)", "incorrect program version")
    fixture = ROOT / "examples/observations.txt"
    values = [Fraction(line.strip()) for line in fixture.read_text().splitlines()
              if line.strip() and not line.lstrip().startswith("#")]
    for protocol in ("finite-seed", "splitmix"):
        for algorithm in ("mean", "sgd"):
            for backend in ("rational", "float", "certified"):
                result = compare(fixture, values, protocol=protocol, algorithm=algorithm, backend=backend,
                                 samples=2000, initial=Fraction(100), initial_text="100")
                if protocol == "splitmix":
                    require(Fraction(result["reference_estimate_exact"]) == Fraction(2593, 1600),
                            "legacy replay no longer matches the published 0.1 reference fixture")
    replay = ["mean", str(fixture), "--samples", "2000", "--seed", "42", "--backend", "rational"]
    require(invoke(replay) == invoke(replay), "same-seed text replay changed its report")
    default = json.loads(invoke(["mean", str(fixture), "--samples", "2", "--json"]))
    require(default["backend"] == "certified" and default["rng_protocol"] == "finite_seed_v1",
            "defaults do not select the certified actual-seed protocol")

    # Test observed execution and replay, without statistical assertions about
    # physical entropy or requiring two random seeds to differ.
    for protocol in ("finite-seed", "splitmix"):
        for algorithm in ("mean", "sgd"):
            for backend in ("rational", "float", "certified"):
                entropy_result = compare(fixture, values, protocol=protocol, algorithm=algorithm,
                                         backend=backend, random_seed=True)
                replay_result = compare(fixture, values, protocol=protocol, algorithm=algorithm,
                                        backend=backend, seed=int(entropy_result["seed"]))
                ignored = {"seed_source", "probability_assumption"}
                require({k: v for k, v in entropy_result.items() if k not in ignored} ==
                        {k: v for k, v in replay_result.items() if k not in ignored},
                        "reported entropy seed did not reproduce the same algorithm execution")

    with tempfile.TemporaryDirectory(prefix="provenchance-cli-") as directory:
        path = Path(directory) / "observations.txt"
        path.write_text("1\n3\n")
        values = [Fraction(1), Fraction(3)]
        for protocol in ("finite-seed", "splitmix"):
            for backend in ("rational", "float", "certified"):
                compare(path, values, algorithm="sgd", backend=backend, protocol=protocol, samples=20,
                        seed=0, epsilon=None, tolerance=Fraction(1, 2))
                compare(path, values, algorithm="sgd", backend=backend, protocol=protocol, samples=1,
                        seed=0, epsilon=None, tolerance=Fraction(1, 4), tolerance_text="0.25")
        compare(path, values, epsilon=Fraction(1, 100000), epsilon_text="0.00001", samples=2)
        compare(path, values, algorithm="sgd", samples=1, epsilon=None,
                tolerance=Fraction(1, 10**12), tolerance_text="1e-12")
        compare(path, values, samples=1, seed=MASK, epsilon=None)
        unsupported_seed = seed_for_word(MASK)
        require(next_word(unsupported_seed)[0] == MASK, "independent inverse word protocol is incorrect")
        for algorithm in ("mean", "sgd"):
            for backend in ("rational", "float", "certified"):
                compare(path, values, algorithm=algorithm, backend=backend, seed=unsupported_seed)
        compare(path, values, algorithm="sgd", seed=unsupported_seed, epsilon=None,
                tolerance=Fraction(1, 2))
        for text, count in (("3.25", 100), ("1e308", 2), ("1e309", 2), ("1e1000", 1),
                            ("1e-400", 1), ("5e-324", 1), ("-0", 1), ("1.2345678901234567", 1)):
            path.write_text(text + "\n")
            for backend in ("rational", "float", "certified"):
                compare(path, [Fraction(text)], samples=count, backend=backend)
        path.write_text("1e308\n")
        compare(path, [Fraction("1e308")], algorithm="sgd", samples=1,
                initial=Fraction("-1e308"), initial_text="-1e308")
        path.write_text("1e309\n")
        compare(path, [Fraction("1e309")], algorithm="sgd", samples=2)
        path.write_text("1\n")
        compare(path, [Fraction(1)], algorithm="sgd", samples=1,
                initial=Fraction(10**16), initial_text="1e16")
        # Largest accepted raw line with a maximal exponent: exact statistics
        # exceed Python's default integer-string limit, while Float overflows.
        text = "1" + "0" * 4089 + "e1000"
        path.write_text(text + "\n0\n")
        for backend in ("rational", "float", "certified"):
            compare(path, [Fraction(text), Fraction(0)], samples=1, backend=backend)
        for arguments, diagnostic in (
            (["--samples", "0"], "--samples must be"), (["--samples", "1000001"], "--samples must be"),
            (["--seed", str(1 << 64)], "--seed must be"), (["--rng", "iid"], "--rng must be"),
            (["--rng"], "--rng requires"), (["--backend", "unknown"], "--backend must be"),
            (["--epsilon", "0"], "must be positive"), (["--epsilon", "-1"], "must be positive"),
            (["--initial", "1"], "available only for sgd"), (["--stop-within", "0.5"], "available only for sgd"),
            (["--samples"], "--samples requires"), (["--seed"], "--seed requires"),
            (["--backend"], "--backend requires"), (["--unknown"], "unrecognized option")):
            invoke(["mean", str(path), *arguments], 2, diagnostic)
        invoke(["sgd", str(path), "--initial", "NaN"], 2, "--initial:")
        invoke(["sgd", str(path), "--stop-within", "0"], 2, "must be positive")
        invoke(["sgd", str(path), "--stop-within", "0.5", "--epsilon", "0.2"], 2, "fixed sample count")
        for option in ("--samples", "--seed"):
            invoke(["mean", str(path), option, "9" * 4096], 2, "20 digits")
        for text, diagnostic in (("# no observations\n", "no observations"), ("1\ninvalid\n", "line 2:"),
                                 ("1e1001\n", "exponent"), ("1e-1001\n", "exponent")):
            path.write_text(text)
            invoke(["mean", str(path)], 2, diagnostic)
        path.write_bytes(b"1\n\xff\n")
        invoke(["mean", str(path)], 2, "not valid UTF-8")
        # The two bytes of the comment's UTF-8 character straddle a read chunk.
        path.write_text("\n" * 65534 + "#é\n1\n")
        compare(path, [Fraction(1)], samples=1, epsilon=None)
        path.write_text("\n" * 200001 + "1\n")
        invoke(["mean", str(path)], 2, "raw lines")
        path.write_text("#" + "a" * 4096 + "\n1\n")
        invoke(["mean", str(path)], 2, "line 1: exceeds the maximum of 4096 bytes")
        path.write_text("1\n" * 100001)
        invoke(["mean", str(path)], 2, "line 100001: dataset exceeds the maximum of 100000 observations")
        path.write_text("1\n" * 100000)
        compare(path, [Fraction(1)] * 100000, samples=1, epsilon=None)
        path.write_bytes((b"#" + b" " * 4094 + b"\n") * 4096 + b"1")
        invoke(["mean", str(path)], 2, "maximum of 16777216 bytes")
        path.write_bytes((b"#" + b" " * 4094 + b"\n") * 4095 + b"#" + b" " * 4092 + b"\n1\n")
        compare(path, [Fraction(1)], samples=1, epsilon=None)
        invoke(["mean", str(Path(directory) / "missing.txt")], 1, "no such file")
    print(f"CLI INTEGRATION: {cases} cases passed", flush=True)
    return cases


if __name__ == "__main__":
    cli_tests()
