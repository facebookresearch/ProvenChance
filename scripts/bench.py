#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Record deterministic end-to-end CLI workloads; timings are observations, not SLAs."""

from __future__ import annotations

from datetime import datetime, timezone
from bisect import bisect_right
from fractions import Fraction
import json
import math
import platform
import re
import statistics
import struct
import sys
import tempfile
import time
from pathlib import Path

from reference import simulate
from frontier_tests import median_reference, matrix_reference
from categorical_tests import check_report as check_categorical_report
from schema import validate
from verification import ROOT, checked, process, require, source_fingerprint


def host_gaussian_fixture() -> tuple[int, int, Fraction]:
    """Independent finite fixture: analytic CDF grid and chronological IEEE ops.

    The fixture rejects words close to grid boundaries. This host calculation
    is regression evidence, not a replacement for the proved CDF enclosures.
    """
    cdf = [0.5 * (1 + math.erf((-8+i/64)/math.sqrt(2))) for i in range(1025)]
    allowance, denominator = Fraction(1, 10**12), 10**12

    def finish(value: float, target: Fraction, radius: Fraction):
        require(math.isfinite(value), "host Gaussian fixture became nonfinite")
        represented = Fraction.from_float(value)
        require(abs(represented-target) <= allowance, "host Gaussian fixture exceeded a local guard")
        return value, represented, radius

    def add(a, b):
        return finish(a[0]+b[0], a[1]+b[1], a[2]+b[2]+allowance)

    def mul(a, b):
        return finish(a[0]*b[0], a[1]*b[1],
                      allowance+abs(a[1])*b[2]+abs(b[1])*a[2]+a[2]*b[2])

    initial = (1.0, Fraction(1), Fraction(0))
    current = initial
    scale = (0.1, Fraction.from_float(0.1), abs(Fraction.from_float(0.1)-Fraction(1, 10)))
    state, mask = 42, (1 << 64)-1
    for n in range(10000):
        state = (state+0x9E3779B97F4A7C15) & mask
        word = ((state ^ (state >> 30))*0xBF58476D1CE4E5B9) & mask
        word = ((word ^ (word >> 27))*0x94D049BB133111EB) & mask
        word ^= word >> 31
        u = word/(1 << 64)
        cell = bisect_right(cdf, u)-1
        require(0 <= cell < 1024 and min(u-cdf[cell], cdf[cell+1]-u) > 1e-12,
                "host Gaussian fixture encountered a tail or ambiguous CDF boundary")
        q = Fraction(-1023+2*cell, 128)
        noise = finish(float(q), q, Fraction(1, 128)+allowance)
        x, r, radius = current
        d = 1.0+x*x
        gradient = finish(2.0*x/(d*d), 2*r/(1+r*r)**2, 2*radius+allowance)
        rate = finish(0.1/((float(n)+1.0)*(1.0+min(1.0, abs(x-1.0)))),
                      Fraction(1, 10)/((n+1)*(1+min(Fraction(1), abs(r-1)))),
                      Fraction(1, 10*(n+1))*radius+allowance)
        update = mul(rate, add(gradient, mul(scale, noise)))
        current = finish(x-update[0], r-update[1], radius+update[2]+allowance)
        widened = current[2]*denominator
        rounded = Fraction(-(-widened.numerator//widened.denominator), denominator)
        current = current[0], current[1], rounded
    return struct.unpack("<Q", struct.pack("<d", current[0]))[0], state, current[2]


def main() -> None:
    before = source_fingerprint()
    checked(["lake", "build", "provenchance", "stochastic_tests"])
    workloads = []
    with tempfile.TemporaryDirectory(prefix="provenchance-bench-") as directory:
        path = Path(directory) / "observations.txt"
        path.write_text("-7.5\n0.1\n20.0\n" * 4000)
        values = [Fraction("-7.5"), Fraction("0.1"), Fraction("20.0")]
        center = sum(values) / 3
        variance = sum((value - center)**2 for value in values) / 3
        for algorithm in ("mean", "sgd"):
            for backend in ("float", "rational", "certified"):
                samples = 100000 if backend == "float" else 10000
                args = [str(ROOT / ".lake/build/bin/provenchance"), algorithm, str(path),
                        "--samples", str(samples), "--seed", "42", "--backend", backend,
                        "--rng", "finite-seed", "--json"]
                expected = simulate(values * 4000, samples=samples, seed=42, algorithm=algorithm,
                                    backend=backend, protocol="finite-seed")
                outputs = []
                durations = []
                for repetition in range(4):
                    start = time.perf_counter()
                    result = process(args, timeout=120, quiet=True)
                    elapsed = time.perf_counter() - start
                    require(result.returncode == 0 and not result.stderr,
                            f"benchmark failed: {algorithm}/{backend}: {result.stderr}")
                    output = json.loads(result.stdout)
                    require(output["observations"] == 12000 and output["samples"] == samples
                            and Fraction(output["population_mean_exact"]) == center
                            and Fraction(output["population_variance_exact"]) == variance
                            and output["rng_protocol"] == "finite_seed_v1"
                            and Fraction(output["reference_estimate_exact"]) == expected["reference"]
                            and Fraction(output["returned_value_exact"]) == expected["represented"]
                            and Fraction(output["arithmetic_error_exact"]) == expected["radius"]
                            and (int(output["float_bits"]) if "float_bits" in output else None) == expected["bits"],
                            "benchmark execution disagrees with the independent finite-seed arithmetic model")
                    outputs.append(result.stdout)
                    if repetition:
                        durations.append(elapsed)
                require(len(set(outputs)) == 1, "benchmark replay was not deterministic")
                workload = {"algorithm": algorithm, "backend": backend, "observations": 12000,
                            "samples": samples, "seed": "42", "repetitions": 3,
                            "rng_protocol": "finite_seed_v1",
                            "warmup_runs": 1, "wall_seconds": durations,
                            "median_wall_seconds": statistics.median(durations)}
                workloads.append(workload)
                print(f"BENCH {algorithm}/{backend}, {samples} samples: "
                      f"median {workload['median_wall_seconds']:.6f}s", flush=True)
    # These native library workloads include their setup and regression guards.
    # Their outputs are also checked against an independent host interpretation.
    block_means = [Fraction(sum((((i+1)*j+(13*i+2)) % 10007) % 17
                                for j in range(10000)), 10000) for i in range(41)]
    expected_median = sorted(block_means)[20]
    gaussian_bits, gaussian_state, gaussian_radius = host_gaussian_fixture()
    require((gaussian_bits, gaussian_state, gaussian_radius) ==
            (4602939353086472833, 6269817706955863162, Fraction(2224518841, 1000000000000)),
            "independent Gaussian host interpretation changed the fixed regression vector")
    for algorithm, samples in (("median", 410000), ("gaussian", 10000)):
        args = [str(ROOT / ".lake/build/bin/stochastic_tests"), "--benchmark", algorithm]
        outputs, durations = [], []
        for repetition in range(4):
            start = time.perf_counter()
            result = process(args, timeout=180, quiet=True)
            elapsed = time.perf_counter() - start
            require(result.returncode == 0 and not result.stderr,
                    f"research benchmark failed: {algorithm}: {result.stderr}")
            if algorithm == "median":
                match = re.fullmatch(r"Median seed fixture: 25/729 failures; large run: "
                                     r"41 blocks × 10000 observations; median (.+)\n", result.stdout)
                require(match is not None and Fraction(match[1]) == expected_median,
                        "native median benchmark disagrees with independent host block arithmetic")
            else:
                match = re.fullmatch(r"Adaptive Gaussian fixture: (.+); radius (.+)\n", result.stdout)
                require(match is not None and
                        struct.unpack("<Q", struct.pack("<d", float(match[1])))[0] == gaussian_bits
                        and Fraction(match[2]) == gaussian_radius,
                        "adaptive Gaussian benchmark changed its independent IEEE fixture or interval")
            outputs.append(result.stdout)
            if repetition:
                durations.append(elapsed)
        require(len(set(outputs)) == 1, "research benchmark replay was not deterministic")
        workload = {"algorithm": algorithm, "backend": "native_library", "samples": samples,
                    "repetitions": 3, "warmup_runs": 1, "wall_seconds": durations,
                    "median_wall_seconds": statistics.median(durations),
                    "scope": "Native library setup, sustained execution and fixture/guard checks"}
        workloads.append(workload)
        print(f"BENCH {algorithm}/native_library, {samples} observations or updates: "
              f"median {workload['median_wall_seconds']:.6f}s", flush=True)
    with tempfile.TemporaryDirectory(prefix="provenchance-native-bench-") as directory:
        folder = Path(directory)

        def native_workload(algorithm: str, arguments: list[str], check_output,
                            *, schema_name: str = "frontier-output.schema.json", **metadata) -> None:
            outputs, durations = [], []
            for repetition in range(4):
                start = time.perf_counter()
                result = process([str(ROOT / ".lake/build/bin/provenchance"), *arguments, "--json"],
                                 timeout=180, quiet=True)
                elapsed = time.perf_counter() - start
                require(result.returncode == 0 and not result.stderr,
                        f"native CLI benchmark failed: {algorithm}: {result.stderr}")
                output = json.loads(result.stdout)
                validate(output, schema_name)
                check_output(output)
                outputs.append(result.stdout)
                if repetition:
                    durations.append(elapsed)
            require(len(set(outputs)) == 1, "native CLI benchmark replay was not deterministic")
            workload = {"algorithm": algorithm, "backend": "native_cli", "repetitions": 3,
                        "warmup_runs": 1, "wall_seconds": durations,
                        "median_wall_seconds": statistics.median(durations), **metadata,
                        "scope": "Actual CLI startup, input preflight, native kernel and JSON report; no exact-shadow sample fold"}
            workloads.append(workload)
            print(f"BENCH {algorithm}/native_cli: median {workload['median_wall_seconds']:.6f}s", flush=True)

        data = folder / "median.txt"
        values = [Fraction("0.1"), Fraction("-1.25"), Fraction(2), Fraction("0.5")]
        data.write_text("0.1\n-1.25\n2\n0.5\n")
        for blocks, samples in [(41, 4096), (129, 2048)]:
            words = list(range(blocks))
            expected = median_reference(values, samples, words)

            def check_median(output, expected=expected):
                require(output["outcome"] == "estimate" and Fraction(output["estimate_exact"]) == expected,
                        "native CLI median benchmark disagrees with independent IEEE model")

            native_workload(f"median_{blocks}", ["median", str(data), "--blocks", str(blocks),
                            "--samples", str(samples), "--epsilon", "1", "--seed-words",
                            ",".join(map(str, words))], check_median,
                            observations=4, samples_per_block=samples, blocks=blocks,
                            total_sampled_observations=blocks*samples)
        n = 64
        A = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
        B = [[(17*i+31*j) % 19 - 9 for j in range(n)] for i in range(n)]
        C = [[2*entry for entry in row] for row in B]
        words = list(range(n))
        matrix_path = folder / "matrix.txt"
        matrix_path.write_text("\n".join(str(entry) for matrix in [A, B, C]
                                         for row in matrix for entry in row) + "\n")
        expected_matrix = matrix_reference([A, B, C], words)

        def check_matrix(output):
            require(output["outcome"] == expected_matrix and output["matrix_vector_products"] == 3,
                    "native CLI Freivalds benchmark disagrees with independent modular model")

        native_workload("freivalds_64", ["matrix-check", str(matrix_path), "--dimension", str(n),
                        "--seed-words", ",".join(map(str, words))], check_matrix,
                        dimension=n, integer_entries=3*n*n, matrix_vector_products=3)
        categorical_path = folder / "categorical.txt"
        categorical_rows = ["0.1", "0.2", "0.7"]
        categorical_path.write_text("\n".join(categorical_rows)+"\n")
        categorical_words = [0, (1 << 64)-1, 0x0123456789abcdef, 0xfedcba9876543210]*32
        native_workload("categorical_1000", ["categorical", str(categorical_path), "--samples", "1000",
                        "--source-words", ",".join(map(str, categorical_words))],
                        lambda output: check_categorical_report(output,categorical_rows,categorical_words,1000,None),
                        schema_name="categorical-output.schema.json", categories=3, samples=1000,
                        source_protocol="buffered_fair_bits_v1", query_budget=None)
    require(before == source_fingerprint(), "sources changed during benchmarks")
    report = {"schema_version": 1, "status": "passed",
              "generated_at": datetime.now(timezone.utc).isoformat(),
              "platform": {"system": platform.system(), "machine": platform.machine()},
              "source_fingerprint": before, "workloads": workloads,
              "scope": "Six diagnostic CLI, two native library and four native CLI workloads; scopes include startup/setup and guards; excludes compilation."}
    destination = ROOT / "docs/BENCHMARKS.json"
    temporary = destination.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    temporary.replace(destination)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError) as error:
        print(f"BENCHMARK FAILED: {error}", file=sys.stderr)
        sys.exit(1)
