#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Turn observed native mean executions into independently checked Lean witnesses.

Every transition is a separate kernel proof. The final theorem uses the proved
source compiler and mean equivalence. Neither native_decide nor a whole-compiler
conformance axiom is used. Inputs and outputs are bound by lossless IEEE bits.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import json
from pathlib import Path
import struct
import sys

from certify import WORK
from execution import capture_native_inputs, check_native_inputs, certify_source, write_native_record
from verification import (ENV, ROOT, audit_lean_source, process, require, sha256, source_fingerprint)


def run(args: list[str], *, env: dict | None = None, stdout=None, success: bool = True):
    result = process(args, env=env, stdout=stdout, timeout=1200)
    if success:
        require(result.returncode == 0,
                f"witness command failed: {' '.join(args)}\n{result.stdout[-3000:]}{result.stderr[-5000:]}")
    return result


def state_literal(state: dict) -> str:
    values = ", ".join(f"Float.ofBits {int(bits)}" for bits in state["stack_bits"])
    return f"⟨[{values}], ⟨{int(state['generator_state'])}⟩⟩"


def lean_witness(report: dict, namespace: str) -> str:
    data = report["input_float_bits"]
    m, n = len(data), report["samples"]
    require(0 < m <= 4096 and 0 < n <= 64, "witness exceeds its bounded checking profile")
    states = [report["initial"]] + report["states"]
    instructions = [".push 0.0"]
    for _ in range(n):
        instructions += [".sample", ".binary .add"]
    instructions += [f".push ({n} : Nat).toFloat", ".binary .div"]
    require(len(states) == len(instructions)+1 and states[-1] == report["final"], "malformed native trace")
    lines = ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
             "public import Stochastic.Verification.Machine", "@[expose] public section",
             f"namespace {namespace}", "open Stochastic Stochastic.Verification.Machine",
             "def inputBits : Array UInt64 := #[" + ", ".join(str(int(bits)) for bits in data) + "]",
             f"def data (i : Fin {m}) : Float := Float.ofBits (inputBits[i.val]'(by change i.val < {m}; exact i.isLt))",
             f"theorem positive : 0 < {m} := by decide"]
    for i, state in enumerate(states):
        lines += [f"def s{i} : State := {state_literal(state)}",
                  f"theorem finite{i} : finiteState s{i} = true := by rfl"]
    for i, instruction in enumerate(instructions):
        lines += [f"def op{i} : Instruction {m} := {instruction}",
                  f"theorem transition{i} : step positive data 128 op{i} s{i} = .ok s{i+1} := by rfl"]
    k = len(instructions)
    lines += [f"def code{k} : List (Instruction {m}) := []", f"def states{k} : List State := []",
              f"theorem checked{k} : checkTrace positive data 128 code{k} s{k} states{k} s{k} = true := by rfl"]
    for i in reversed(range(k)):
        lines += [f"def code{i} : List (Instruction {m}) := op{i} :: code{i+1}",
                  f"def states{i} : List State := s{i+1} :: states{i+1}",
                  f"theorem checked{i} : checkTrace positive data 128 code{i} s{i} states{i} s{k} = true := by",
                  f"  change (decide (step positive data 128 op{i} s{i} = .ok s{i+1}) && finiteState s{i+1} &&",
                  f"    checkTrace positive data 128 code{i+1} s{i+1} states{i+1} s{k}) = true",
                  f"  rw [decide_eq_true transition{i}, finite{i+1}, checked{i+1}]",
                  "  rfl"]
    lines += [f"theorem source_code : compile (meanSource {m} {n}) = code0 := by rfl",
              f"theorem execution : (sampleMean MeanOps.floating {n} (by decide) {m} positive data).run",
              f"    ⟨{int(report['seed'])}⟩ 128 = .ok (Float.ofBits {int(report['output_bits'])}, ⟨{int(report['final']['generator_state'])}⟩) := by",
              f"  rw [← meanSource_denote {m} positive data {n} (by decide)]",
              f"  apply sourceTrace_sound positive data 128 (meanSource {m} {n}) _ states0 _ _",
              "  rw [source_code]", f"  exact checked0", f"end {namespace}", ""]
    return "\n".join(lines)


def certify_witness(input_path: Path, samples: int, seed: int, label: str) -> dict:
    captured = capture_native_inputs(label, input_path=input_path,
                                     executables=("provenchance", "stochastic_export"))
    WORK.mkdir(parents=True, exist_ok=True)
    before = sha256(input_path)
    executable = ROOT/".lake/build/bin/provenchance"
    executable_hash = sha256(executable)
    trace_path = WORK / f"{label}.execution.json"
    exporter = str(ROOT / ".lake/build/bin/stochastic_export")
    run(["lake", "env", exporter, "--trace-mean", str(input_path), str(samples), str(seed), str(trace_path)])
    report = json.loads(trace_path.read_text())
    require(report["schema_version"] == 1 and report["native_runner_agreement"] is True
            and report["samples"] == samples and report["seed"] == str(seed), "invalid native trace report")
    rows = [line.strip() for line in input_path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    expected_bits = [str(struct.unpack("<Q", struct.pack("<d", float(row)))[0]) for row in rows]
    require(expected_bits == report["input_float_bits"]
            and [Fraction(row) for row in rows] == [Fraction(q) for q in report["input_rationals"]],
            "native parser input disagrees with an independent decimal/IEEE interpretation")
    observed = json.loads(run([str(ROOT / ".lake/build/bin/provenchance"), "mean", str(input_path),
                              "--samples", str(samples), "--seed", str(seed), "--backend", "float",
                              "--rng", "splitmix", "--json"]).stdout)
    output_bits = struct.unpack("<Q", struct.pack("<d", float(observed["sample_mean"])))[0]
    require(output_bits == int(report["output_bits"]) and observed["observations"] == len(report["input_float_bits"]),
            "CLI input/output disagrees with recorded execution")
    module = "StochasticExecutionWitness" + "".join(part.title() for part in label.split("-"))
    output_negative = json.loads(json.dumps(report))
    output_negative["states"][-1]["stack_bits"][0] = str(int(report["output_bits"]) ^ 1)
    output_negative["final"] = output_negative["states"][-1]
    output_negative["output_bits"] = output_negative["final"]["stack_bits"][0]
    generator_negative = json.loads(json.dumps(report))
    generator_negative["states"][-1]["generator_state"] = str(int(report["final"]["generator_state"]) ^ 1)
    generator_negative["final"] = generator_negative["states"][-1]
    trace_hash = sha256(trace_path)
    checked = certify_source(lean_witness(report,module),module,label,
                             {"altered_output":lean_witness(output_negative,module+"Bad"),
                              "altered_generator_state":lean_witness(generator_negative,module+"Bad")})
    require(before == sha256(input_path) and executable_hash == sha256(executable)
            and trace_hash == sha256(trace_path),
            "SplitMix input, executable or native trace changed during certification")
    check_native_inputs(captured, trace_path, trace_hash, input_path=input_path)
    return {"label": label, "protocol": "splitmix64_rejection_v1", "algorithm": "mean",
            "input_sha256": before, "samples": samples, "seed": str(seed),
            "input_observations": len(report["input_float_bits"]), "output_bits": report["output_bits"],
            "final_generator_state": report["final"]["generator_state"],
            "chronological_instructions": len(report["states"]),
            "native_trace_sha256": trace_hash, "native_executable_sha256": executable_hash,
            "independent_input_interpretation": True, **checked, **captured}


def release_witnesses() -> dict:
    before = source_fingerprint()
    results = [certify_witness(ROOT / "examples/observations.txt", n, seed, label)
               for n, seed, label in [(6, 42, "fixture-six"), (8, 0, "fixture-eight"), (12, (1 << 64)-1, "fixture-twelve")]]
    from finite_witness import release_witnesses as finite_release_witnesses
    results += finite_release_witnesses()
    from research_witness import release_witnesses as bit_release_witnesses
    results += bit_release_witnesses()
    from sr_witness import release_witnesses as sr_release_witnesses
    results += sr_release_witnesses()
    from sr_kwise_witness import release_witnesses as sr_kwise_release_witnesses
    results += sr_kwise_release_witnesses()
    from even_witness import release_witnesses as even_release_witnesses
    results += even_release_witnesses()
    from sr_vector_witness import release_witnesses as sr_vector_release_witnesses
    results += sr_vector_release_witnesses()
    from cp_witness import release_witnesses as cp_release_witnesses
    results += cp_release_witnesses()
    from sketch_witness import release_witnesses as sketch_release_witnesses
    results += sketch_release_witnesses()
    from categorical_witness import release_witnesses as categorical_release_witnesses
    results += categorical_release_witnesses()
    require(before == source_fingerprint(), "sources changed during execution certification")
    for witness in results:
        write_native_record(witness)
    record = {"schema_version": 1, "status": "passed", "generated_at": datetime.now(timezone.utc).isoformat(),
              "source_fingerprint": before, "witnesses": results,
              "contract": "Observed finite-horizon executions match independently checked source models, including exact fallbacks; no universal hardware axiom"}
    destination = ROOT / "docs/EXECUTION_WITNESSES.json"
    temporary = destination.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    temporary.replace(destination)
    print(f"INDEPENDENT EXECUTION WITNESSES: {len(results)} native runs", flush=True)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    parser.add_argument("--samples", type=int, default=8)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    try:
        if args.input is None:
            release_witnesses()
        else:
            require(0 < args.samples <= 64 and 0 <= args.seed < (1 << 64), "invalid execution-witness sample count or seed")
            result = certify_witness(args.input.resolve(), args.samples, args.seed, "user")
            if args.report:
                args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    except (RuntimeError, OSError, ValueError, KeyError) as error:
        print(f"EXECUTION CERTIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
