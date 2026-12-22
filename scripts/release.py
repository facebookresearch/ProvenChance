#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Package only validated, independently certified source. Never publish remotely."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from nanoda import verify_binary
from release_archive import write_source_archive
from release_evidence import write_release_evidence
from source_theorems import inventory as source_theorem_inventory
from contracts import CLI_REPORT_FUNCTIONS
from verification import ROOT, package_version, project_sources, require, sha256, source_fingerprint


def release_files() -> list[Path]:
    names = ["README.md", "LICENSE", "THIRD_PARTY_NOTICES.md", "CONTRIBUTING.md", "CODE_OF_CONDUCT.md",
             "CHANGELOG.md", ".gitignore", "lakefile.toml", "lake-manifest.json",
             "lean-toolchain", "ProvenChance.lean", "Stochastic.lean", "StochasticTests.lean", "Main.lean", "RuntimeTests.lean",
             "Dockerfile", "Dockerfile.checker", ".dockerignore"]
    paths = {ROOT / name for name in names}
    paths.update(path for path in (ROOT / "tools/nanoda").rglob("*") if path.is_file())
    for directory in ("Stochastic", "StochasticTests", "StochasticTools"):
        paths.update((ROOT / directory).rglob("*.lean"))
    for directory, patterns in (("scripts", ("*.py", "*.json", "*.txt")),
                                ("containers", ("*.py", "*.json")),
                                ("docs", ("*.md", "*.schema.json")),
                                ("examples", ("*.txt",)), ("LICENSES", ("*.txt",)),
                                (".github/workflows", ("*.yml",))):
        for pattern in patterns:
            paths.update((ROOT / directory).glob(pattern))
    paths.update((ROOT / "scripts/native_reference_templates").glob("*.lean.in"))
    paths.update(ROOT / "docs" / name
                 for name in ("CERTIFICATION.json", "VALIDATION.json", "BENCHMARKS.json",
                              "EXECUTION_WITNESSES.json", "CONTAINER_VALIDATION.json", "RANDALG_BENCHMARKS.json"))
    paths.add(ROOT / "docs/SOURCE_THEOREMS.json")
    paths.add(ROOT / "docs/STATEMENT_PACKET.json")
    paths.update((ROOT / "docs").glob("*.json"))
    container = json.loads((ROOT / "docs/CONTAINER_VALIDATION.json").read_text())
    evidence_directory = Path(container["evidence_directory"])
    require(evidence_directory.as_posix() in {"docs/platforms/ubuntu-24.04-arm64",
                                            "docs/platforms/ubuntu-24.04-amd64"},
            "unexpected Ubuntu evidence directory")
    paths.update(ROOT / evidence_directory / name for name in container["records_sha256"])
    require(set(project_sources()) <= paths, "release would omit a certified Lean source")
    require({ROOT / relative for relative in source_fingerprint()["files"]} <= paths,
            "release would omit a fingerprinted verification input")
    for path in paths:
        require(path.is_file() and not path.is_symlink(), f"missing or symlinked release file: {path}")
    return sorted(paths)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path,
                        help="New output directory; default: dist/provenchance-VERSION")
    args = parser.parse_args()
    current = source_fingerprint()
    certification = json.loads((ROOT / "docs/CERTIFICATION.json").read_text())
    validation = json.loads((ROOT / "docs/VALIDATION.json").read_text())
    for label, record in (("certification", certification), ("validation", validation)):
        require(record.get("schema_version") == 1 and record.get("status") == "passed",
                f"successful {label} record required")
        require(record["source_fingerprint"] == current, f"{label} is stale; rerun scripts/check.py")
    require(validation["certification_sha256"] == sha256(ROOT / "docs/CERTIFICATION.json"),
            "full validation does not bind the current mathematical certificate")
    written = source_theorem_inventory()
    require(json.loads((ROOT / "docs/SOURCE_THEOREMS.json").read_text()) == written
            and certification.get("written_library_theorems") == {key: written[key] for key in
                ("scope", "counting_unit", "source_authored_theorem_commands", "explicitly_private_commands")},
            "written theorem-command inventory is missing or stale")
    packet = json.loads((ROOT / "docs/STATEMENT_PACKET.json").read_text())
    require(packet.get("status") == "passed" and packet.get("source_fingerprint") == current
            and packet.get("packet_sha256") == sha256(ROOT / "docs/HEADLINE_STATEMENTS.md")
            and packet.get("written_library_theorems") == certification.get("written_library_theorems")
            and packet.get("missing_name_rejected") is True,
            "current strict statement packet is missing or stale")
    container = json.loads((ROOT / "docs/CONTAINER_VALIDATION.json").read_text())
    require(container.get("schema_version") == 1 and container.get("status") == "passed"
            and container.get("source_fingerprint") == current
            and container.get("platform") in {"linux/arm64", "linux/amd64"}
            and container.get("network_during_verification") == "none",
            "clean offline Ubuntu Docker verification is missing or stale; run scripts/docker.py")
    evidence_directory = Path(container.get("evidence_directory", ""))
    require(evidence_directory.as_posix() ==
            "docs/platforms/ubuntu-24.04-" + container["platform"].split("/")[1],
            "unexpected Ubuntu evidence directory")
    records = container.get("records_sha256", {})
    require(set(records) == {"CERTIFICATION.json", "VALIDATION.json", "EXECUTION_WITNESSES.json",
                             "BENCHMARKS.json", "CONTAINER.json"}, "incomplete Ubuntu evidence")
    for name, digest in records.items():
        path = ROOT / evidence_directory / name
        record = json.loads(path.read_text())
        require(path.is_file() and not path.is_symlink() and sha256(path) == digest
                and record.get("status") == "passed" and record.get("source_fingerprint") == current,
                f"Ubuntu evidence is incomplete, modified, or stale: {name}")
    native_platform = validation.get("platform", {})
    require(native_platform.get("system") == "Darwin",
            "a separate native macOS validation record is required for this release candidate")
    execution_path = ROOT / "docs/EXECUTION_WITNESSES.json"
    require(execution_path.is_file(), "independent native execution witnesses are required")
    execution = json.loads(execution_path.read_text())
    require(execution.get("schema_version") == 1 and execution.get("status") == "passed"
            and execution.get("source_fingerprint") == current
            and len(execution.get("witnesses", [])) >= 42,
            "native execution witnesses are incomplete or stale; rerun scripts/check.py")
    require(validation.get("execution_witnesses_sha256") == sha256(execution_path)
            and validation.get("independently_checked_native_executions") == len(execution["witnesses"]),
            "full validation does not bind the native execution witnesses")
    _, independent_pins = verify_binary()
    require(certification.get("independent_kernel", {}).get("independent_checker_pins") == independent_pins
            and certification["independent_kernel"].get("binary_sha256") == independent_pins["binary"]["sha256"]
            and all(witness.get("independent_checker_pins") == independent_pins
                    for witness in execution["witnesses"]),
            "certification or execution witnesses used a different independent checker package")
    require(all(witness.get("nanoda") == "passed" and witness.get("lean_kernel") == "passed"
                and witness.get("native_executable_sha256") == validation["native_executable_sha256"]["provenchance"]
                and witness.get("source_fingerprint") == current
                and witness.get("source_export_correspondence", {}).get("passed") is True
                and witness.get("source_export_correspondence", {}).get("topological_graph_checked") is True
                and witness.get("source_export_correspondence", {}).get("source_expression_provenance_checked") is True
                and witness.get("source_export_correspondence", {}).get("separate_export_expression_provenance_checked") is True
                and witness.get("independent_input_interpretation") is True
                and witness.get("altered_output_rejected") is True
                and ((witness.get("protocol") in {"finite_seed_v1", "splitmix64_rejection_v1"}
                      and witness.get("altered_generator_state_rejected") is True)
                     or (witness.get("protocol") == "buffered_fair_bits_v1"
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_query_cost_rejected") is True)
                     or (witness.get("protocol") in {"scaled_affine_binary64_sr_v1", "block_xor_binary64_sr_v1"}
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_operation_count_rejected") is True)
                     or (witness.get("protocol") == "native_even_anytime_execution_v1"
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_operation_count_rejected") is True
                         and witness.get("altered_statistical_bound_rejected") is True
                         and witness.get("altered_bound_application_flag_rejected") is True
                         and witness.get("altered_vacuous_interval_flag_rejected") is True
                         and witness.get("complete_standard_json_report_checked") is True
                         and witness.get("standard_json_fields_checked") == 38
                         and witness.get("bound_application_flag_checked") is True
                         and witness.get("vacuous_interval_flag_checked") is True)
                     or (witness.get("protocol") == "native_fixed_vector_sr_execution_v1"
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_generator_state_rejected") is True
                         and witness.get("altered_operation_count_rejected") is True
                         and witness.get("altered_statistical_bound_rejected") is True
                         and witness.get("complete_standard_json_report_checked") is True
                         and witness.get("standard_json_fields_checked") == 38
                         and witness.get("preparation_checked") is True
                         and witness.get("ensemble_probability_checked") is True)
                     or (witness.get("protocol") == "native_cp_execution_v1"
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_operation_count_rejected") is True
                         and witness.get("altered_statistical_bound_rejected") is True
                         and witness.get("complete_standard_json_report_checked") is True
                         and witness.get("standard_json_fields_checked") == 24
                         and witness.get("ensemble_probability_checked") is True)
                     or (witness.get("protocol") == "native_ams_execution_v1"
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_generator_state_rejected") is True
                         and witness.get("altered_operation_count_rejected") is True
                         and witness.get("altered_statistical_bound_rejected") is True
                         and witness.get("complete_standard_json_report_checked") is True
                         and witness.get("standard_json_fields_checked") == 22
                         and witness.get("ensemble_probability_checked") is True)
                     or (witness.get("protocol") == "categorical_binary64_ddg_v1"
                         and witness.get("altered_source_words_rejected") is True
                         and witness.get("altered_query_cost_rejected") is True
                         and witness.get("altered_generator_state_rejected") is True
                         and witness.get("altered_statistical_bound_rejected") is True
                         and witness.get("complete_report_checked") is True
                         and witness.get("report_fields_checked") == 26
                         and witness.get("preparation_checked") is True
                         and witness.get("normalized_sampler_law_checked") is True
                         and witness.get("actual_buffered_batch_checked") is True))
                for witness in execution["witnesses"]), "native execution evidence failed its release contract")
    for witness in execution["witnesses"]:
        controls = {name.removesuffix("_rejected") for name, value in witness.items()
                    if name.startswith("altered_") and name.endswith("_rejected") and value is True}
        evidence = witness.get("negative_control_evidence", {})
        require(len(controls) >= 2 and set(evidence) == controls,
                f"actual false-claim diagnostics are incomplete: {witness['label']}")
        for entry in evidence.values():
            for field in ("source", "diagnostic"):
                relative = Path(entry.get(field, ""))
                require(not relative.is_absolute() and ".." not in relative.parts
                        and relative.parent.as_posix() == ".lake/certification",
                        "tampering evidence path escapes the certification directory")
                path = ROOT/relative
                require(path.is_file() and not path.is_symlink()
                        and sha256(path) == entry.get(field+"_sha256"),
                        f"tampering evidence is missing or changed: {relative}")
    require({witness.get("protocol") for witness in execution["witnesses"]} ==
            {"finite_seed_v1", "splitmix64_rejection_v1", "buffered_fair_bits_v1", "scaled_affine_binary64_sr_v1",
             "block_xor_binary64_sr_v1", "native_even_anytime_execution_v1", "native_fixed_vector_sr_execution_v1",
             "native_cp_execution_v1", "native_ams_execution_v1", "categorical_binary64_ddg_v1"}
            and {witness.get("algorithm") for witness in execution["witnesses"]}
            == {"mean", "sgd", "bernoulli", "ieee-prefix", "ieee-down", "ieee-nearest", "fixed_input_binary64_sr_v1",
                "fixed_input_kwise_binary64_sr_v1", "native_anytime_even_v1", "native_fixed_vector_binary64_sr_v1",
                "certify_freivalds_v1", "ams_frequency_v1", "categorical_binary64_ddg_v1"}
            and any(witness.get("seed_fallback") is True for witness in execution["witnesses"])
            and any(witness.get("numerical_fallback") is True for witness in execution["witnesses"]),
            "checked execution coverage must include all protocols, SGD, and total fallbacks")
    require(len({item["label"] for item in execution["witnesses"]}) == len(execution["witnesses"])
            and sum(item.get("protocol") == "finite_seed_v1" for item in execution["witnesses"]) >= 10
            and sum(item.get("protocol") == "splitmix64_rejection_v1" for item in execution["witnesses"]) >= 3,
            "legacy execution coverage must be preserved without duplicate fixtures")
    require(any(item.get("label") == "finite-sgd-default-thousand"
                and item.get("algorithm") == "sgd" and item.get("samples") == 1000
                and item.get("protocol") == "finite_seed_v1" for item in execution["witnesses"]),
            "SGD execution coverage must include the complete default 1,000-step trace")
    bit_witnesses = [item for item in execution["witnesses"] if item.get("protocol") == "buffered_fair_bits_v1"]
    even_witnesses = [item for item in execution["witnesses"] if item.get("protocol") == "native_even_anytime_execution_v1"]
    require(len(even_witnesses) >= 3
            and any(item.get("maximal_moment") == 6 and item.get("horizon") == 1000
                    and item.get("samples_used") == 1000 for item in even_witnesses)
            and any(item.get("maximal_moment") == 32 for item in even_witnesses)
            and any(item.get("outcome") == "stopped" and item.get("samples_used", 0) < item.get("horizon", 0)
                    for item in even_witnesses),
            "higher-order execution coverage must include the full default, order 32, and early stopping")
    vector_witnesses = [item for item in execution["witnesses"]
                        if item.get("protocol") == "native_fixed_vector_sr_execution_v1"]
    require(len(vector_witnesses) >= 3
            and {item.get("maximal_moment") for item in vector_witnesses} >= {4, 6, 32}
            and any(item.get("rows", 0) > item.get("maximal_moment", 0) for item in vector_witnesses)
            and any(item.get("label") == "sr-vector-subnormal" for item in vector_witnesses)
            and all(len(item.get("generated_module_sources_sha256", {})) >= 4
                    and item.get("native_executable_sha256") == validation["native_executable_sha256"]["provenchance"]
                    for item in vector_witnesses),
            "fixed-vector SR must include nontrivial vector, subnormal and order-32 source-bound reports")
    cp_witnesses = [item for item in execution["witnesses"] if item.get("protocol") == "native_cp_execution_v1"]
    require(len(cp_witnesses) >= 3
            and any(item.get("dimension") == 4 and item.get("trials") == 128
                    and item.get("bisections") == 48 for item in cp_witnesses)
            and any(item.get("label") == "cp-wrong-answer" for item in cp_witnesses)
            and any(item.get("unavailable_trials", 0) > 0 for item in cp_witnesses),
            "CP execution must cover the full default, a false product and unavailable entropy trials")
    sketch_witnesses = [item for item in execution["witnesses"] if item.get("protocol") == "native_ams_execution_v1"]
    require(len(sketch_witnesses) >= 3
            and any(item.get("rows") == 128 for item in sketch_witnesses)
            and {item.get("label") for item in sketch_witnesses} >=
                {"ams-default", "ams-high-words", "ams-repeated-replay-words"},
            "AMS execution must cover the full default, high source words and repeated replay words")
    require(all(item.get("native_executable_sha256") == validation["native_executable_sha256"]["provenchance"]
                and len(item.get("generated_module_sources_sha256", {})) >=
                    (4 if item.get("protocol") == "native_cp_execution_v1" else 5)
                and len(item.get("negative_control_evidence", {})) >= 4
                for item in cp_witnesses+sketch_witnesses),
            "CP and AMS reports must bind the executable, every helper and actual tampering diagnostics")
    categorical_witnesses = [item for item in execution["witnesses"]
                            if item.get("protocol") == "categorical_binary64_ddg_v1"]
    categorical_profiles = {item.get("label"): item for item in categorical_witnesses}
    require(len(categorical_witnesses) >= 4
            and set(categorical_profiles) >= {"categorical-default-1000", "categorical-subnormal-1075",
                                             "categorical-deterministic-empty-source", "categorical-all-exhausted"},
            "categorical execution must include every required default, subnormal, pure and exhausted profile")
    default = categorical_profiles["categorical-default-1000"]
    rare = categorical_profiles["categorical-subnormal-1075"]
    pure = categorical_profiles["categorical-deterministic-empty-source"]
    exhausted = categorical_profiles["categorical-all-exhausted"]
    require(default.get("samples") == 1000 and default.get("query_budget") is None
            and default.get("accepted") == 1000 and default.get("fuel_exhaustions") == 0
            and rare.get("samples") == 1 and rare.get("query_budget") is None and rare.get("queries") == 1075
            and rare.get("input_float_bits") == ["4607182418800017408", "1"] and rare.get("accepted") == 1
            and pure.get("samples") == 1000 and pure.get("queries") == 0 and pure.get("source_words") == []
            and pure.get("accepted") == 1000 and pure.get("fuel_exhaustions") == 0
            and exhausted.get("samples") == 1000 and exhausted.get("query_budget") == 1
            and exhausted.get("queries") == 1000 and exhausted.get("accepted") == 0
            and exhausted.get("fuel_exhaustions") == 1000,
            "categorical execution profile was weakened")
    require(all(item.get("native_executable_sha256") == validation["native_executable_sha256"]["provenchance"]
                and item.get("source_fingerprint") == current
                and len(item.get("generated_module_sources_sha256", {})) >= 5
                and len(item.get("negative_control_evidence", {})) == 5
                for item in categorical_witnesses),
            "categorical reports must bind the executable, every helper and all five actual tampering diagnostics")
    require(len(bit_witnesses) >= 6
            and {item.get("algorithm") for item in bit_witnesses}
            == {"bernoulli", "ieee-prefix", "ieee-down", "ieee-nearest"}
            and any(item.get("algorithm") == "bernoulli" and item.get("parameter") == "1"
                    and item.get("query_count") == 1074 for item in bit_witnesses)
            and any(item.get("query_count") == 1075 for item in bit_witnesses),
            "bit execution witnesses must cover exact Float parameters, subnormals, and both IEEE rounding modes")
    require(any(witness.get("samples") == 1000 and witness.get("protocol") == "finite_seed_v1"
                for witness in execution["witnesses"]),
            "the default 1000-sample diagnostic execution must have an independent witness")
    sr_witnesses = [item for item in execution["witnesses"] if item.get("protocol") == "scaled_affine_binary64_sr_v1"]
    require(len(sr_witnesses) >= 3 and {item.get("algorithm") for item in sr_witnesses} == {"fixed_input_binary64_sr_v1"}
            and any(item.get("blocks") == 128 for item in sr_witnesses)
            and all(item.get("altered_variance_rejected") is True
                    and item.get("altered_statistical_bound_rejected") is True for item in sr_witnesses),
            "SR witnesses must cover recursive execution and the default 128 blocks")
    sr_kwise_witnesses = [item for item in execution["witnesses"] if item.get("protocol") == "block_xor_binary64_sr_v1"]
    require(len(sr_kwise_witnesses) >= 4
            and {item.get("algorithm") for item in sr_kwise_witnesses} == {"fixed_input_kwise_binary64_sr_v1"}
            and any(item.get("independence_order", 0) % 2 == 1 for item in sr_kwise_witnesses)
            and any(item.get("independence_order", 0) % 2 == 0 for item in sr_kwise_witnesses)
            and any(item.get("independence_order") == 1 for item in sr_kwise_witnesses)
            and any(item.get("blocks") == 128 and item.get("independence_order") == 4 for item in sr_kwise_witnesses)
            and all(item.get("altered_variance_rejected") is True
                    and item.get("altered_statistical_bound_rejected") is True for item in sr_kwise_witnesses),
            "k-wise SR witnesses must cover both bias directions, order one, default execution, and statistical constants")
    require(certification["independent_kernel"]["name"] == "nanoda"
            and certification["independent_kernel"]["version"] == "nanoda_bin 0.4.33",
            "required independent kernel certificate missing")
    require(set(certification["axiom_allowlist"]) == {"propext", "Classical.choice", "Quot.sound"},
            "certificate axiom policy differs from the release policy")
    require(all(certification["negative_controls"].get(name) is True for name in (
                "valid_export_accepted", "ill_typed_proof_rejected", "unused_forbidden_axiom_rejected",
                "different_valid_statement_passed_kernels_and_rejected_by_correspondence",
                "valid_weakened_source_passed_kernels_and_rejected_by_reviewed_contract")),
            "checker negative controls did not pass")
    require(all(group["nanoda"] == "passed" and group["lean_kernel_from_export"] == "passed"
                and group.get("source_export_correspondence", {}).get("passed") is True
                and group.get("source_export_correspondence", {}).get("topological_graph_checked") is True
                and group.get("source_export_correspondence", {}).get("source_expression_provenance_checked") is True
                and group.get("source_export_correspondence", {}).get("separate_export_expression_provenance_checked") is True
                for group in certification["groups"]), "incomplete mathematical checking")
    library_group = next(group for group in certification["groups"]
                         if group["name"] == "library-and-proof-tests")
    require(packet.get("protected_heads") == library_group["reviewed_contracts"]["reviewed_headlines"]
            and packet.get("named_public_library_theorems") ==
                library_group["reviewed_contracts"]["named_public_library_theorems"],
            "statement packet declaration counts differ from certification")
    require(library_group.get("reviewed_contracts", {}).get("passed") is True
            and {item["baseline"] for item in library_group["reviewed_contracts"].get("baselines", [])}
            == {"contracts.json", "contracts-v0.4.json", "contracts-native-laws.json",
                "contracts-hutchinson-grid53.json", "contracts-sketch-median.json", "contracts-gaussian-native.json",
                "contracts-exponential-laplace.json", "contracts-continuous-compiler.json",
                "contracts-moment-invariants.json", "contracts-categorical-block.json",
                "contracts-watermarks.json", "contracts-library-api.json", "contracts-release-review.json",
                "contracts-research.json"}
            and library_group["reviewed_contracts"].get("complete_named_public_library_theorem_coverage") is True
            and library_group["reviewed_contracts"].get("named_public_library_theorems", 0) > 0
            and library_group["reviewed_contracts"].get("complete_named_public_cli_definition_coverage") is True
            and set(library_group["reviewed_contracts"].get("protected_cli_report_functions", [])) == CLI_REPORT_FUNCTIONS,
            "all fourteen source-contract baselines, named public library theorems and CLI definitions must be protected")
    certified = [name for group in certification["groups"] for name in group["modules"]]
    expected = [".".join(path.relative_to(ROOT).with_suffix("").parts) for path in project_sources()]
    require(sorted(certified) == sorted(expected)
            and certification["module_count"] == len(expected), "incomplete certificate coverage")
    require(validation["runtime_test_groups"] >= 72 and validation["cli_integration_cases"] >= 126
            and validation.get("frontier_integration_cases", 0) >= 44
            and validation.get("anytime_integration_cases", 0) >= 50
            and validation.get("even_anytime_integration_cases", 0) >= 47
            and validation.get("statistical_certification_cases", 0) >= 34
            and validation.get("sketch_integration_cases", 0) >= 42
            and validation.get("bit_trace_integration_cases", 0) >= 43
            and validation.get("stochastic_rounding_integration_cases", 0) >= 34
            and validation.get("kwise_stochastic_rounding_integration_cases", 0) >= 36
            and validation.get("fixed_vector_stochastic_rounding_integration_cases", 0) >= 55
            and validation.get("categorical_integration_cases", 0) >= 51,
            "required runtime/integration coverage is missing")
    benchmark = ROOT / "docs/BENCHMARKS.json"
    require(benchmark.is_file(), "benchmark record required; run scripts/bench.py")
    data = json.loads(benchmark.read_text())
    require(data["status"] == "passed" and data["source_fingerprint"] == current,
            "benchmark record is stale; rerun scripts/bench.py")
    required_workloads = {(algorithm, backend) for algorithm in ("mean", "sgd")
                          for backend in ("float", "rational", "certified")} | {
                              ("median", "native_library"), ("gaussian", "native_library"),
                              ("median_41", "native_cli"), ("median_129", "native_cli"),
                              ("freivalds_64", "native_cli"), ("categorical_1000", "native_cli")}
    require({(item["algorithm"], item["backend"]) for item in data["workloads"]} == required_workloads
            and all(item["repetitions"] == 3 and item["warmup_runs"] == 1
                    and len(item["wall_seconds"]) == 3 for item in data["workloads"]),
            "required reproducible benchmark workloads are missing")
    paired_path = ROOT / "docs/RANDALG_BENCHMARKS.json"
    paired = json.loads(paired_path.read_text())
    require(paired.get("status") == "passed" and paired.get("source_fingerprint") == current
            and paired.get("source_sha256") == sha256(ROOT / "StochasticTests/RandAlgBench.lean")
            and paired.get("export_sha256") == sha256(ROOT / ".lake/certification/library-and-proof-tests.ndjson")
            and paired.get("repetitions") == 5 and len(paired.get("pairs", [])) == 8
            and all(item.get("exported_theorem_types_identical") is True
                    and len(item.get("automated_heartbeats", [])) == 5
                    and len(item.get("manual_heartbeats", [])) == 5 for item in paired["pairs"]),
            "paired proof benchmark is incomplete or stale; rerun scripts/randalg_bench.py")
    version = package_version()
    require(validation["program_version"] == version, "package and validated program versions differ")
    prefix = f"provenchance-{version}"
    paths = release_files()
    require(set(current["files"]) <= {path.relative_to(ROOT).as_posix() for path in paths},
            "release would omit a source-fingerprinted file")
    hashes = {path.relative_to(ROOT).as_posix(): sha256(path) for path in paths}
    destination = args.output_dir or ROOT / "dist" / prefix
    if not destination.is_absolute():
        destination = ROOT / destination
    require(not destination.exists() and not destination.is_symlink(),
            "release output directory already exists; choose a new --output-dir")
    destination.parent.mkdir(parents=True, exist_ok=True)
    require(not destination.parent.is_symlink(), "release output parent is a symlink")
    destination.mkdir()
    evidence_assets = write_release_evidence(destination,current,container)
    manifest = {"schema_version": 1, "version": version, "license": "CC-BY-NC-4.0",
                "source_fingerprint_sha256": current["sha256"], "files_sha256": hashes,
                "logical_certification": "nanoda 0.4.33; see docs/CERTIFICATION.json",
                "ubuntu_verification": "docs/CONTAINER_VALIDATION.json",
                "native_macos_verification": "docs/VALIDATION.json",
                "evidence_archives": evidence_assets,
                "scope": "Unreleased candidate"}
    archive = destination / f"{prefix}.tar.gz"
    archive_record = write_source_archive(ROOT, archive, prefix, hashes, manifest)
    require(current == source_fingerprint(), "sources changed while packaging")
    require(all(sha256(ROOT / name) == digest for name, digest in hashes.items()),
            "release content changed while packaging")
    digest = archive_record["sha256"]
    archive.with_suffix(".gz.sha256").write_text(f"{digest}  {archive.name}\n")
    assets = [archive_record,*evidence_assets]
    release_manifest = {**manifest,"assets":assets}
    manifest_path = destination / "RELEASE.json"
    manifest_path.write_text(json.dumps(release_manifest,sort_keys=True,indent=2)+"\n")
    checksums = [f"{asset['sha256']}  {asset['file_name']}" for asset in assets]
    checksums.append(f"{sha256(manifest_path)}  RELEASE.json")
    (destination / "SHA256SUMS").write_text("\n".join(checksums)+"\n")
    print(f"RELEASE SOURCE ARCHIVE: {archive.relative_to(ROOT)} ({archive.stat().st_size} bytes)")
    print(f"SHA256: {digest}")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError) as error:
        print(f"RELEASE BLOCKED: {error}", file=sys.stderr)
        sys.exit(1)
