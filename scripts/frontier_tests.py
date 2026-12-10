#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Check native application outputs against independent host arithmetic."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import random
import tempfile

from reference import PRIME, finite_pair, seed_for_word
from schema import validate
from verification import ROOT, process, require


def median_reference(values: list[Fraction], samples: int, words: list[int]) -> Fraction | None:
    outputs: list[Fraction] = []
    for word in words:
        pair = finite_pair(word)
        if pair is None:
            return None
        a, b = pair
        total = 0.0
        for counter in range(samples):
            total += float(values[((a * counter + b) % PRIME) % len(values)])
        outputs.append(Fraction.from_float(total / samples))
    return sorted(outputs)[len(outputs) // 2]


def matrix_reference(matrices: list[list[list[int]]], words: list[int]) -> str:
    decoded = [finite_pair(word) for word in words]
    if any(pair is None for pair in decoded):
        return "seed_rejected"
    vector = [pair[0] for pair in decoded if pair is not None]

    def mul(matrix: list[list[int]], vector: list[int]) -> list[int]:
        return [sum(a * b for a, b in zip(row, vector)) % PRIME for row in matrix]

    A, B, C = matrices
    return "accept_mod_prime" if mul(A, mul(B, vector)) == mul(C, vector) else "reject_mod_prime"


def frontier_tests() -> int:
    cases = 0
    executable = str(ROOT / ".lake/build/bin/provenchance")

    def invoke(args: list[str], *, code: int = 0, message: str | None = None) -> dict | None:
        nonlocal cases
        result = process([executable, *args], timeout=120, quiet=True)
        require(result.returncode == code, f"frontier CLI exit: {result.returncode}: {result.stderr}")
        if code:
            require(message is not None and message in result.stderr, "missing frontier CLI diagnostic")
            require(not result.stdout, "failed frontier command produced a successful report")
            output = None
        else:
            require(not result.stderr, "successful frontier command wrote a diagnostic")
            output = json.loads(result.stdout)
            validate(output, "frontier-output.schema.json")
        cases += 1
        return output

    def source_fields(output: dict, words: list[int], source: str = "explicit_word_vector") -> None:
        require(output["schema_version"] == 1 and output["seed_words"] == list(map(str, words))
                and output["seed_source"] == source
                and output["reference_seed_law"] == "uniform_joint_uint64_vector"
                and output["ensemble_bound_proved"] is True
                and output["bound_applies_to_this_run"] is False
                and output["physical_source_law_proved"] is False,
                "joint seed law or replay metadata changed")
        failure = 1 - Fraction(PRIME**2, 2**64)**len(words)
        require(Fraction(output["seed_rejection_probability_exact"]) == failure,
                "incorrect exact whole-vector rejection probability")

    with tempfile.TemporaryDirectory(prefix="provenchance-frontier-") as directory:
        folder = Path(directory)
        data = folder / "data.txt"
        values = [Fraction("0.1"), Fraction("-1.25"), Fraction(2), Fraction("0.5")]
        data.write_text("0.1\n-1.25\n2\n0.5\n")
        for blocks, samples in [(1, 128), (3, 128), (41, 4096), (129, 2048)]:
            words = list(range(blocks))
            output = invoke(["median", str(data), "--blocks", str(blocks), "--samples", str(samples),
                             "--epsilon", "1", "--seed-words", ",".join(map(str, words)), "--json"])
            assert output is not None
            source_fields(output, words)
            expected = median_reference(values, samples, words)
            require(output["outcome"] == "estimate" and Fraction(output["estimate_exact"]) == expected,
                    "native median disagrees with independent chronological IEEE arithmetic")
            require(output["estimator_target"] == "population_mean", "median target is misreported")
            R = max(abs(Fraction.from_float(float(value))) for value in values)
            conversion = max(abs(Fraction.from_float(float(value)) - value) for value in values)
            numerical = conversion + Fraction(samples + 1, 2**53) * R + Fraction(1, 2**1075)
            bias = Fraction(2 * len(values), PRIME) * (R + conversion)
            require(Fraction(output["known_represented_range_exact"]) == R
                    and Fraction(output["input_conversion_allowance_exact"]) == conversion
                    and Fraction(output["numerical_allowance_exact"]) == numerical
                    and Fraction(output["residue_bias_allowance_exact"]) == bias
                    and Fraction(output["deviation_threshold_exact"]) == 1 + numerical + bias
                    and Fraction(output["successful_error_probability_bound_exact"]) == Fraction(8, 9)**blocks,
                    "native median certificate does not match the a-priori formula")
            require(output["vacuous_interval"] is (1+numerical+bias >= R),
                    "native median interval width flag differs from its reported range and radius")
            require(not any("population_mean" in field or "population_variance" in field
                            or "reference_estimate" in field for field in output),
                    "native median report added a full-population oracle computation")

        # A concrete deterministic replay can violate the ensemble interval.
        population = [Fraction(line) for line in (ROOT / "examples/observations.txt").read_text().splitlines()
                      if line.strip() and not line.lstrip().startswith("#")]
        high = max(population)
        word = seed_for_word(population.index(high))
        require(finite_pair(word) == (0,population.index(high)), "crafted affine seed is not constant")
        adversarial = invoke(["median", str(ROOT / "examples/observations.txt"), "--seed-words",
                              ",".join([str(word)]*41), "--json"])
        assert adversarial is not None
        source_fields(adversarial,[word]*41)
        require(adversarial["outcome"] == "estimate" and Fraction(adversarial["estimate_exact"]) == high
                and abs(high-sum(population)/len(population)) > Fraction(adversarial["deviation_threshold_exact"])
                and adversarial["bound_applies_to_this_run"] is False,
                "adversarial replay was presented as an individual statistical certificate")

        # OS samples are checked only for lossless replay, not for physical uniformity.
        output = invoke(["median", str(data), "--blocks", "3", "--samples", "128", "--epsilon", "1", "--json"])
        assert output is not None
        words = list(map(int, output["seed_words"]))
        source_fields(output, words, "system_entropy")
        replay = invoke(["median", str(data), "--blocks", "3", "--samples", "128", "--epsilon", "1",
                         "--seed-words", ",".join(map(str, words)), "--json"])
        assert replay is not None
        require({k: v for k, v in output.items() if k != "seed_source"} ==
                {k: v for k, v in replay.items() if k != "seed_source"}, "entropy median failed replay")

        rejected = invoke(["median", str(data), "--blocks", "1", "--samples", "128", "--epsilon", "1",
                           "--seed-words", "3558559446808474027", "--json"])
        assert rejected is not None
        require(rejected["outcome"] == "seed_rejected" and "estimate_exact" not in rejected,
                "rejected entropy was silently replaced by an estimate")
        for options, diagnostic in [(["--blocks", "2"], "--blocks must be odd"),
                                    (["--blocks", "257"], "--blocks must be odd"),
                                    (["--samples", "1000001"], "--samples must be"),
                                    (["--blocks", "255"], "total sampled observations"),
                                    (["--epsilon", "0"], "--epsilon must be positive"),
                                    (["--dimension", "4"], "only for matrix-check")]:
            invoke(["median", str(data), *options, "--json"], code=2, message=diagnostic)
        invoke(["median", str(data), "--seed-words", "18446744073709551616", "--json"],
               code=2, message="each seed word")
        invoke(["median", str(data), "--seed-words", "0", "--json"], code=1, message="exactly 41 seed words")
        invoke(["median", str(data), "--samples", "1", "--epsilon", "0.01", "--json"],
               code=1, message="known-range precision")
        for text, diagnostic in [("1e1000\n", "finite Float representation"),
                                 ("1e308\n", "finite native mean plan")]:
            data.write_text(text)
            invoke(["median", str(data), "--json"], code=1, message=diagnostic)

        # First-checkpoint exits, a genuinely delayed exit, and no conclusion.
        for value, sign in [("1", "positive"), ("-1", "negative")]:
            data.write_text(value + "\n")
            output = invoke(["median", str(data), "--stop-sign", "--checkpoints", "64,128",
                             "--blocks", "3", "--epsilon", "0.5", "--seed-words", "0,1,2", "--json"])
            assert output is not None
            require(output["outcome"] == "sign_conclusion" and output["sign"] == sign
                    and output["selected_samples_per_block"] == 64
                    and len(output["visited_checkpoints"]) == 1,
                    "sign stopping did not return at the first excluding interval")
            require(Fraction(output["simultaneous_error_probability_bound_exact"]) ==
                    min(1, 2 * Fraction(8, 9)**3), "checkpoint multiplicity was not charged")
        data.write_text("0\n" * 256 + "4\n" * 256)
        seed = seed_for_word(1 << 32)  # Affine slope one, intercept zero.
        output = invoke(["median", str(data), "--stop-sign", "--checkpoints", "256,512",
                         "--blocks", "3", "--epsilon", "1", "--seed-words", ",".join([str(seed)] * 3), "--json"])
        assert output is not None
        require(output["outcome"] == "sign_conclusion" and output["sign"] == "positive"
                and output["selected_samples_per_block"] == 512
                and [Fraction(item["estimate_exact"]) for item in output["visited_checkpoints"]] == [0, 2],
                "stopping failed the deterministic delayed-exclusion fixture")
        data.write_text("0\n")
        output = invoke(["median", str(data), "--stop-sign", "--checkpoints", "1,2",
                         "--blocks", "3", "--epsilon", "1", "--seed-words", "0,1,2", "--json"])
        assert output is not None
        require(output["outcome"] == "no_sign_conclusion" and len(output["visited_checkpoints"]) == 2
                and "sign" not in output and "estimate_exact" not in output,
                "non-excluding intervals were reported as a sign conclusion")
        rejected = invoke(["median", str(data), "--stop-sign", "--samples", "1", "--blocks", "1",
                           "--seed-words", "3558559446808474027", "--json"])
        assert rejected is not None
        require(rejected["outcome"] == "seed_rejected" and rejected["visited_checkpoints"] == [],
                "stopping ignored seed rejection")
        for options, diagnostic in [(["--checkpoints", "1,2"], "requires --stop-sign"),
                                    (["--stop-sign", "--checkpoints", "2,1"], "strictly increasing"),
                                    (["--stop-sign", "--checkpoints", "1,1"], "strictly increasing"),
                                    (["--stop-sign", "--checkpoints", ",".join(map(str, range(1, 18)))], "at most 16"),
                                    (["--stop-sign", "--checkpoints", "0,1"], "--samples must be")]:
            invoke(["median", str(data), *options, "--json"], code=2, message=diagnostic)
        # A later invalid plan must be rejected even if the first interval would exclude zero.
        data.write_text("1e306\n")
        invoke(["median", str(data), "--stop-sign", "--checkpoints", "64,128", "--blocks", "1",
                "--epsilon", "6e305", "--seed-words", "0", "--json"], code=1, message="finite native mean plan")

        rng = random.Random(314159)
        matrix_path = folder / "matrices.txt"
        for n in (1, 4, 16, 64):
            A = [[rng.randrange(-100, 101) for _ in range(n)] for _ in range(n)]
            B = [[rng.randrange(-100, 101) for _ in range(n)] for _ in range(n)]
            C = [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            words = list(range(n))
            for wrong in (False, True):
                if wrong:
                    C[0][0] += 1
                matrices = [A, B, C]
                matrix_path.write_text("\n".join(str(value) for matrix in matrices
                                               for row in matrix for value in row) + "\n")
                output = invoke(["matrix-check", str(matrix_path), "--dimension", str(n),
                                 "--seed-words", ",".join(map(str, words)), "--json"])
                assert output is not None
                source_fields(output, words)
                require(output["outcome"] == matrix_reference(matrices, words)
                        and output["matrix_vector_products"] == 3 and output["modulus"] == PRIME
                        and Fraction(output["false_accept_probability_bound_exact"]) == Fraction(1, PRIME),
                        "executed matrix verification disagrees with independent modular arithmetic")
                require(output["outcome"] == ("reject_mod_prime" if wrong else "accept_mod_prime"),
                        "nonzero test coordinate failed the deterministic matrix fixture")

        matrix_path.write_text("1\n2\n2\n")
        rejected = invoke(["matrix-check", str(matrix_path), "--dimension", "1", "--seed-words",
                           "3558559446808474027", "--json"])
        assert rejected is not None
        require(rejected["outcome"] == "seed_rejected", "matrix decoder failure was ignored")
        for options, diagnostic in [([], "--dimension must be"),
                                    (["--dimension", "129"], "--dimension must be"),
                                    (["--samples", "10"], "only for median")]:
            invoke(["matrix-check", str(matrix_path), *options, "--json"], code=2, message=diagnostic)
        matrix_path.write_text("1\n2\n")
        invoke(["matrix-check", str(matrix_path), "--dimension", "1", "--seed-words", "0", "--json"],
               code=1, message="exactly 3 integers")
        matrix_path.write_text("1.5\n2\n3\n")
        invoke(["matrix-check", str(matrix_path), "--dimension", "1", "--seed-words", "0", "--json"],
               code=1, message="exact integers")
        # The API's contract is modular equality; an aliased integer product may pass.
        matrix_path.write_text(f"1\n2\n{2+PRIME}\n")
        alias = invoke(["matrix-check", str(matrix_path), "--dimension", "1", "--seed-words", "0", "--json"])
        assert alias is not None
        require(alias["outcome"] == "accept_mod_prime", "modular contract was replaced by integer equality")

    print(f"FRONTIER INTEGRATION: {cases} cases passed", flush=True)
    return cases


if __name__ == "__main__":
    frontier_tests()
