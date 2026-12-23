#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Build, independently certify, and exercise the pinned project with pinned schema validation."""

from __future__ import annotations

from datetime import datetime, timezone
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import platform

from certify import certify
from cli_tests import cli_tests
from frontier_tests import frontier_tests
from anytime_tests import anytime_tests
from even_tests import even_tests
from cp_tests import cp_tests
from sketch_tests import sketch_tests
from bit_trace_tests import bit_trace_tests
from sr_tests import run as sr_tests
from sr_kwise_tests import run as sr_kwise_tests
from sr_vector_tests import run as sr_vector_tests
from categorical_tests import run_cases as categorical_tests
from witness import release_witnesses
from verification import (ROOT, ENV, checked, native_executable_fingerprint, package_version,
                          audit_lean_source, dependency_integrity, project_sources, require, sha256,
                          source_audit, source_fingerprint)


def run(args: list[str], *, timeout: int = 1800) -> str:
    return checked(args, timeout=timeout).stdout


def source_guard_controls() -> None:
    """Imported safety metadata must not permit unsafe source declarations."""
    with tempfile.TemporaryDirectory(prefix="source-guards-", dir=ROOT / ".lake") as directory:
        source = Path(directory) / "Guard.lean"
        header = "-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.\n"
        for valid in ("def tag := Lean.DefinitionSafety.unsafe",
                      "def tag := Lean.DefinitionSafety.partial",
                      '/- nested /- axiom unsafe -/ sorry -/ def text := "native_decide"'):
            source.write_text(header + valid + "\n")
            audit_lean_source(source)
        for invalid in ("unsafe def escaped := 0", "partial def escaped := 0",
                        "axiom escaped : True", "theorem escaped : True := by sorry",
                        "theorem escaped : True := by native_decide",
                        "def escaped := Lean.ofReduceBool", "@[implemented_by hidden] def escaped := 0",
                        "def tag := Lean.DefinitionSafety.unsafe\nunsafe def escaped := 0"):
            source.write_text(header + invalid + "\n")
            try:
                audit_lean_source(source)
            except RuntimeError as error:
                require("forbidden proof token" in str(error), "source guard failed for another reason")
            else:
                raise RuntimeError("source guard accepted a forbidden declaration or proof token")
    print("SOURCE GUARD CONTROLS: metadata accepted; forbidden declarations and proof tokens rejected", flush=True)




def runtime_tests() -> int:
    executable = str(ROOT / ".lake" / "build" / "bin" / "stochastic_tests")
    result = checked([executable], timeout=1800)
    require(not result.stderr, f"native tests wrote errors: {result.stderr}")
    summary = re.search(r"(?m)^(\d+)/(\d+) runtime test groups passed$", result.stdout)
    require(summary is not None, "native executable did not run the runtime test entry point")
    passed, total = map(int, summary.groups())
    require(passed == total and total >= 75, "native runtime coverage is incomplete")
    require(len(re.findall(r"(?m)^PASS ", result.stdout)) == total,
            "native runtime summary does not match executed test groups")
    for marker in (
        "walsh-three: 10922 character, 6698 level, 60 sampler and 513 timeline references",
        "walsh-three laws: 35 pair, 60 triple, 2052 timed and 36 prefix references",
        "freivalds-circuit: 84 integer-reference fixtures, exact costs and queries",
        "fresh-precision: 320 endpoint and 144 adaptive references",
        "research-frontier anytime: exact rational/subnormal boundaries, invalid inspections, shared key and capital",
        "research-frontier robust watermark: 4000 integer-reference tokens, five edit variants, strict readers",
        "research-frontier PRF: 63 complete failure compilers, exact block queries and charged work",
        "research-frontier Gibbs: full transition rows, detailed balance and partition at 3–6 sites",
    ):
        require(result.stdout.count(marker) == 1, "new research-frontier runtime coverage is incomplete")
    require(result.stdout.count("  PASS Gaussian case ") == 35
            and "35/35 Gaussian native cases passed;" in result.stdout,
            "Gaussian native reference coverage is incomplete")
    require("  PASS Gaussian source: 32-byte request, one read, exact replay, short/long rejection, reader failure"
            in result.stdout, "Gaussian byte-source IO coverage is incomplete")
    require(result.stdout.count("  PASS Exponential case ") == 40
            and result.stdout.count("  PASS Laplace case ") == 46
            and "86/86 Exponential/Laplace native cases and 10 IO cases passed;" in result.stdout,
            "Exponential/Laplace native reference coverage is incomplete")
    for kind in ("Exponential", "Laplace"):
        require(f"  PASS {kind} source: 32-byte request, one read, exact replay, short/long rejection, reader failure"
                in result.stdout, f"{kind} byte-source IO coverage is incomplete")
    require(result.stdout.count("  PASS Parameterized Exponential case ") == 60
            and result.stdout.count("  PASS Parameterized Gaussian case ") == 107
            and result.stdout.count("  PASS Parameterized Laplace case ") == 107
            and "274/274 Parameterized native cases, 15 IO cases and constructor checks passed;" in result.stdout,
            "Parameterized native reference coverage is incomplete")
    for kind in ("Exponential", "Gaussian", "Laplace"):
        require(f"  PASS Parameterized {kind} source: 32-byte request, one read, exact replay, short/long rejection, reader failure"
                in result.stdout, f"Parameterized {kind} source coverage is incomplete")
    require("  PASS Parameterized constructors: finite decoding, extreme positive rates/scales, invalid mean/scale rejection"
            in result.stdout, "Parameterized constructor validation is incomplete")
    require(result.stdout.count("  PASS Continuous algorithm: ") == 26
            and "26/26 Continuous algorithm fixtures and 16 failure cases passed" in result.stdout,
            "Shared continuous compiler execution coverage is incomplete")
    require("  PASS Continuous algorithm failures: four malformed reads, two reader exceptions, unchecked fuel and compiled tape exhaustion"
            in result.stdout, "Continuous compiler source/fuel failure coverage is incomplete")
    require("  PASS Mixed algorithm failures: four malformed reads, two reader exceptions, unchecked fuel and compiled tape exhaustion" in result.stdout
            and "  PASS Continuous finite boundaries: empty/oversized support rejected; maximum support preserves 127 bits and one read" in result.stdout,
            "Mixed finite/continuous source and cardinality boundaries are incomplete")
    require(result.stdout.count("  PASS Moment invariant: ") == 48
            and "48/48 Moment invariant fixtures, 9 altered-certificate checks and 6 source/fuel failures passed"
            in result.stdout, "Symbolic moment invariant native coverage is incomplete")
    require(result.stdout.count("  PASS Categorical block: ") == 277
            and "277/277 Categorical block fixtures and 9 source/profile failure controls passed"
            in result.stdout, "Joint categorical block execution/failure coverage is incomplete")
    for prefix, count in [
        ("watermark-vector ", 50), ("watermark-source ", 5), ("watermark-failure ", 6),
        ("watermark-key ", 5), ("polynomial-case ", 140), ("polynomial-source ", 6),
        ("polynomial-failure ", 9), ("polynomial-indexed ", 3), ("polynomial-registry ", 4),
        ("watermark-token ", 5), ("watermark-token-failure ", 8),
        ("speculative-case ", 216), ("speculative-failure ", 16), ("speculative-boundary ", 1),
        ("speculative-buffer ", 24), ("speculative-dense ", 1),
        ("refined-watermark-case ", 140), ("refined-watermark-failure ", 9),
        ("refined-watermark-token ", 5), ("refined-watermark-token-failure ", 7),
        ("refined-watermark-token-source-failure ", 3), ("refined-watermark-registry ", 2),
        ('cftp-case ', 301),
        ('cftp-profile-failure ', 12),
        ('cftp-source-failure ', 6),
        ('cftp-buffer ', 16),
        ('cftp-unbounded ', 645),
        ('cftp-unbounded-failure ', 4),
        ('finite-path ', 720),
        ('finite-path-failure ', 28),
        ('finite-path-stationary ', 70),
        ('finite-path-stationary-failure ', 4),
        ('unbiased-mcmc ', 768),
        ('unbiased-mcmc-failure ', 14),
        ('window-case ', 612),
        ('window-failure ', 9),
        ('window-zero ', 1),
        ('dual-speculative-case ', 360),
        ('dual-speculative-failure ', 8),
        ('dual-key-codec ', 7),
        ('dual-key-failure allocation', 1),
        ('gaussian-vector-case ', 60),
        ('gaussian-confidence-case ', 32),
        ('gaussian-profile-failure ', 9),
        ('gaussian-reader-failure ', 3),
        ('gaussian-resource-failure ', 9),
        ('gaussian-chosen-case ', 48),
        ('gaussian-chosen-profile-failure ', 9),
        ('gaussian-chosen-reader-failure ', 6),
        ('gaussian-chosen-resource-failure ', 9),
        ('gumbel-case ', 72),
        ('gumbel-reader-failure ', 5),
        ('gumbel-profile-failure ', 11),
        ('gumbel-resource ', 2),
        ('gumbel-array-entry ', 2),
        ('gumbel-large-argmax ', 1),
        ('pixel-case ', 27),
        ('pixel-quantization', 19),
        ('pixel-all-identities ', 1),
        ('pixel-profile-failure ', 6),
        ('pixel-reader-failure ', 4),
        ('pixel-resource-failure ', 9),
        ('gumbel-speculative-case ', 320),
        ('gumbel-speculative-reader-failure ', 6),
        ('gumbel-speculative-profile-failure ', 22),
        ('hybrid-speculative-fallback ', 100),
        ('hybrid-speculative-reader-failure ', 3),
        ('hybrid-speculative-profile-failure ', 4),
    ]:
        require(len(re.findall(r"(?m)^" + re.escape(prefix), result.stdout)) == count,
                "independent native/source/profile coverage differs: " + prefix)
    return total


def exact_reference_regeneration() -> None:
    """Recompute stored-Float DDG and buffer expectations independently of Lean."""
    with tempfile.TemporaryDirectory(prefix="speculative-reference-", dir=ROOT / ".lake") as directory:
        for script, fixture in [("speculative_reference.py", "speculative-fixtures.json"),
                                ("speculative_buffer_reference.py", "speculative-buffer-fixtures.json")]:
            output = Path(directory) / fixture
            run([sys.executable, "scripts/" + script, "--output", str(output)], timeout=120)
            require(json.loads(output.read_text()) == json.loads((ROOT / "scripts" / fixture).read_text()),
                    "independent exact reference differs from frozen fixture: " + fixture)
    print("EXACT REFERENCE REGENERATION PASS: 216 decoder and 24 shared-buffer cases", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true",
                        help="build, audit, and test without writing release certification records")
    args = parser.parse_args()
    sources = project_sources()
    before = source_fingerprint()
    source_audit(sources)
    source_guard_controls()
    run([sys.executable, "scripts/source_theorems_tests.py"], timeout=120)
    run([sys.executable, "scripts/contract_amendments_tests.py"], timeout=120)
    run([sys.executable, "scripts/contracts_version_tests.py"], timeout=120)
    run([sys.executable, "scripts/evidence_tests.py"], timeout=120)
    run([sys.executable, "scripts/memory_evidence_tests.py"], timeout=120)
    memory_label = "verify-" + datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-%f")
    memory_controls = run([sys.executable, "scripts/memory_guard_tests.py", "--label",
                           memory_label],
                          timeout=240)
    memory_count = re.search(r"Memory guard controls PASS: (\d+)", memory_controls)
    require(memory_count is not None and int(memory_count.group(1)) == 8,
            "memory guard controls did not complete")
    from evidence import EvidenceBuilder
    from memory_evidence import collect as collect_memory_evidence
    memory_directory = Path(os.environ.get('PROVENCHANCE_MEMORY_EVIDENCE_DIR',
                                          ROOT / '.lake/memory-records')).resolve()
    require(memory_directory.is_relative_to(ROOT),
            'full verification requires memory receipts within the project evidence tree')
    memory_path = (memory_directory / (memory_label + '.controls.json')).relative_to(ROOT).as_posix()
    memory_evidence = collect_memory_evidence(EvidenceBuilder(ROOT), memory_path, before)
    # A from-scratch build on a 3-core CI runner can take well over an hour.
    run(["lake", "build"], timeout=10800)
    # tooling_tests.py elaborates generated Lean files that import the built library.
    run([sys.executable, "scripts/tooling_tests.py"], timeout=600)
    dependency_revisions = dependency_integrity()
    executables = native_executable_fingerprint()
    audit = run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "StochasticTests/Audit.lean"])
    count = re.search(r"Axiom audit passed for (\d+) project declarations", audit)
    require(count is not None, "the transitive axiom audit did not run")
    exact_reference_regeneration()
    from native_references import verify as verify_native_references
    verify_native_references()
    native_groups = runtime_tests()
    run([sys.executable, "scripts/research_chacha_native.py"], timeout=1800)
    run([sys.executable, "scripts/research_privacy_cli.py"], timeout=1200)
    cli_cases = cli_tests()
    require(cli_cases >= 126, "CLI integration coverage is incomplete")
    frontier_cases = frontier_tests()
    require(frontier_cases >= 44, "native application integration coverage is incomplete")
    anytime_cases = anytime_tests()
    require(anytime_cases >= 50, "single-stream anytime integration coverage is incomplete")
    even_cases = even_tests()
    require(even_cases >= 47, "higher-order native anytime replay coverage is incomplete")
    certification_cases = cp_tests()
    require(certification_cases >= 34, "exact statistical certification coverage is incomplete")
    sketch_cases = sketch_tests()
    require(sketch_cases >= 42, "executed frequency-sketch replay coverage is incomplete")
    bit_cases = bit_trace_tests()
    require(bit_cases >= 43, "native buffered bit-sampler replay coverage is incomplete")
    sr_cases = sr_tests()
    require(sr_cases >= 34, "native binary64 stochastic-rounding replay coverage is incomplete")
    sr_kwise_cases = sr_kwise_tests()
    require(sr_kwise_cases >= 36, "general k-wise binary64 stochastic-rounding replay coverage is incomplete")
    sr_vector_cases = sr_vector_tests()
    require(sr_vector_cases >= 55, "fixed-vector stochastic-rounding replay coverage is incomplete")
    categorical_cases = categorical_tests()
    require(categorical_cases >= 51, "exact categorical native replay coverage is incomplete")
    if args.quick:
        require(before == source_fingerprint(), "sources changed during development verification")
        print(f"DEVELOPMENT CHECK PASSED: build, axiom audit, {native_groups} native groups, "
              f"{cli_cases} diagnostic CLI cases, {frontier_cases} native application cases, "
              f"{anytime_cases} anytime cases, {even_cases} higher-order anytime cases, "
              f"{certification_cases} statistical certification cases, "
              f"{sketch_cases} sketch cases, {bit_cases} bit traces, {sr_cases} stochastic-rounding cases, "
              f"{sr_kwise_cases} general k-wise stochastic-rounding cases; "
              f"{sr_vector_cases} fixed-vector stochastic-rounding cases; "
              f"{categorical_cases} exact categorical cases; "
              "independent release certification requires the full gate", flush=True)
        return
    independent = certify(build=False)
    executions = release_witnesses()
    require(executables == native_executable_fingerprint(), "executables changed during validation")
    require(before == source_fingerprint(), "sources changed during full verification")
    require(dependency_revisions == dependency_integrity(), "dependencies changed during validation")
    record = {"schema_version": 1, "status": "passed",
              "generated_at": datetime.now(timezone.utc).isoformat(),
              "platform": {"system": platform.system(), "machine": platform.machine()},
              "program_version": package_version(),
              "source_fingerprint": before, "module_count": len(sources),
              "axiom_audit_declarations": int(count.group(1)),
              "runtime_test_groups": native_groups, "cli_integration_cases": cli_cases,
              "memory_guard_control_cases": int(memory_count.group(1)),
              "memory_guard_controls": memory_evidence,
              "frontier_integration_cases": frontier_cases, "anytime_integration_cases": anytime_cases,
              "even_anytime_integration_cases": even_cases,
              "statistical_certification_cases": certification_cases,
              "sketch_integration_cases": sketch_cases,
              "bit_trace_integration_cases": bit_cases,
              "stochastic_rounding_integration_cases": sr_cases,
              "kwise_stochastic_rounding_integration_cases": sr_kwise_cases,
              "fixed_vector_stochastic_rounding_integration_cases": sr_vector_cases,
              "categorical_integration_cases": categorical_cases,
              "dependency_revisions": dependency_revisions,
              "certification_sha256": sha256(ROOT / "docs/CERTIFICATION.json"),
              "execution_witnesses_sha256": sha256(ROOT / "docs/EXECUTION_WITNESSES.json"),
              "independently_checked_native_executions": len(executions["witnesses"]),
              "native_executable_sha256": executables,
              "independent_kernel": independent["independent_kernel"]}
    destination = ROOT / "docs/VALIDATION.json"
    temporary = destination.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    temporary.replace(destination)
    print(f"VERIFIED: build, axiom audit, {native_groups} runtime groups, {cli_cases} CLI cases, "
          f"and nanoda certification of all {len(sources)} modules",
          flush=True)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.SubprocessError) as error:
        print(f"VERIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
