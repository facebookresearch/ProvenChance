#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Compare reviewed theorem types and their project model definitions exactly.

The canonical graph stores complete nodes, not statement hashes. Proof bodies
may change; theorem types and reachable project definitions are protected.
Export parsing and file IO remain parts of the documented trusted tooling.
"""

from __future__ import annotations

import argparse
from array import array
from collections import OrderedDict
import copy
import hashlib
import json
from pathlib import Path

from verification import ROOT, require, source_fingerprint
from contract_amendments import verify_amendment
from contracts_version import amend_snapshot, validate_metadata
from verification import package_version

CLI_REPORT_FUNCTIONS = {"Stochastic.CLI.Frontier.medianReport", "Stochastic.CLI.Frontier.gridReport",
                        "Stochastic.CLI.Anytime.report", "Stochastic.CLI.Even.report"}


class ExpressionIndex:
    """Index every expression without retaining millions of proof nodes in RAM.

    Contract comparison visits only types and reachable model bodies. The full
    export is still independently kernel-checked; indexing does not omit nodes
    from that check. Each offset is a byte offset into the immutable export.
    """
    def __init__(self, path: Path):
        self.offsets = array("Q")
        self.reader = path.open("rb")
        self.cache = OrderedDict()

    def record(self, index: int, offset: int) -> None:
        require(type(index) is int and index == len(self.offsets),
                "expression IDs are not consecutive in the pinned export format")
        self.offsets.append(offset)

    def __getitem__(self, index: int) -> dict:
        require(type(index) is int and 0 <= index < len(self.offsets), "unknown expression ID")
        if index in self.cache:
            self.cache.move_to_end(index)
            return self.cache[index]
        self.reader.seek(self.offsets[index])
        entry = json.loads(self.reader.readline())
        require(entry.get("ie") == index, "expression offset disagrees with its index")
        node = {key: value for key, value in entry.items() if key != "ie"}
        self.cache[index] = node
        if len(self.cache) > 8192:
            self.cache.popitem(last=False)
        return node

    def __del__(self):
        reader = getattr(self, "reader", None)
        if reader is not None:
            reader.close()


class ExportGraph:
    def __init__(self, path: Path):
        self.names = {0: []}
        self.levels = {0: {"zero": True}}
        self.expressions = ExpressionIndex(path)
        self.declarations = {}
        self.groups = {}
        self.metadata = None
        offset = 0
        with path.open("rb") as stream:
            for line_number, line in enumerate(stream, 1):
                line_offset = offset
                offset += len(line)
                entry = json.loads(line)
                if "meta" in entry:
                    require(line_number == 1 and self.metadata is None, "misplaced metadata")
                    self.metadata = entry["meta"]
                elif "in" in entry:
                    index = entry["in"]
                    value = entry.get("str", entry.get("num"))
                    require(index not in self.names and value["pre"] in self.names,
                            "invalid structural name")
                    part = {"str": value["str"]} if "str" in value else {"num": value["i"]}
                    self.names[index] = self.names[value["pre"]] + [part]
                elif "il" in entry:
                    index = entry["il"]
                    require(index not in self.levels, "duplicate universe")
                    self.levels[index] = {k: v for k, v in entry.items() if k != "il"}
                elif "ie" in entry:
                    index = entry["ie"]
                    self.expressions.record(index, line_offset)
                else:
                    values = [(kind, entry[kind]) for kind in
                              ["def", "thm", "opaque", "axiom", "quot"] if kind in entry]
                    if "inductive" in entry:
                        group = entry["inductive"]
                        group_names = [v["name"] for category in ["types", "ctors", "recs"]
                                       for v in group[category]]
                        for name in group_names:
                            self.groups[name] = group_names
                        values.extend((category, value) for category in ["types", "ctors", "recs"]
                                      for value in group[category])
                    for kind, value in values:
                        name = value["name"]
                        require(name in self.names and name not in self.declarations,
                                "duplicate or unnamed declaration")
                        self.declarations[name] = (kind, value)
        require(self.metadata is not None and self.metadata["lean"] ==
                {"githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "version": "4.36.0"},
                "unrecognized Lean export")
        self.by_name = {".".join(str(p.get("str", p.get("num"))) for p in parts): name
                        for name, parts in self.names.items() if name in self.declarations}

    def children(self, index):
        node = self.expressions[index]
        if "app" in node:
            return [node["app"]["fn"], node["app"]["arg"]]
        for kind in ["lam", "forallE"]:
            if kind in node:
                return [node[kind]["type"], node[kind]["body"]]
        if "letE" in node:
            return [node["letE"]["type"], node["letE"]["value"], node["letE"]["body"]]
        if "proj" in node:
            return [node["proj"]["struct"]]
        require(set(node) <= {"bvar", "sort", "const", "natVal", "strVal"},
                f"unsupported expression node: {set(node)}")
        return []

    def model_closure(self, headlines, owned):
        pending = [self.by_name[name] for name in headlines]
        protected = set()
        visited_expressions = set()
        while pending:
            name = pending.pop()
            if name in protected:
                continue
            protected.add(name)
            pending.extend(n for n in self.groups.get(name, []) if n in owned)
            kind, value = self.declarations[name]
            roots = [value["type"]]
            if kind in {"def", "opaque"} and "value" in value:
                roots.append(value["value"])
            if kind == "recs":
                roots.extend(rule["rhs"] for rule in value["rules"])
            while roots:
                index = roots.pop()
                if index in visited_expressions:
                    continue
                visited_expressions.add(index)
                roots.extend(self.children(index))
                node = self.expressions[index]
                if "const" in node and node["const"]["name"] in owned:
                    pending.append(node["const"]["name"])
        return protected

    def snapshot(self, headlines, owned):
        require(all(name in self.by_name for name in headlines), "missing reviewed theorem")
        protected = self.model_closure(headlines, owned)
        encoder = CanonicalGraph(self)
        declarations = []
        for name in sorted(protected, key=lambda n: json.dumps(self.names[n], sort_keys=True)):
            kind, value = self.declarations[name]
            metadata = {}
            for field, data in value.items():
                if field in {"name", "type", "value", "levelParams", "hints"}:
                    continue
                if field in {"all", "ctors"}:
                    metadata[field] = [self.names[n] for n in data]
                elif field == "induct":
                    metadata[field] = self.names[data]
                elif field == "rules":
                    metadata[field] = [{"ctor": self.names[r["ctor"]], "nfields": r["nfields"],
                                        "rhs": encoder.expression(r["rhs"])} for r in data]
                else:
                    metadata[field] = data
            record = {"name": self.names[name], "kind": kind, "metadata": metadata,
                      "level_params": [self.names[n] for n in value.get("levelParams", [])],
                      "type": encoder.expression(value["type"])}
            if kind in {"def", "opaque"} and "value" in value:
                record["body"] = encoder.expression(value["value"])
            declarations.append(record)
        return {"headlines": sorted(headlines), "declarations": declarations,
                "universes": encoder.universes, "expressions": encoder.expressions}


class CanonicalGraph:
    def __init__(self, source):
        self.source = source
        self.universes = []
        self.expressions = []
        self.universe_ids = {}
        self.expression_ids = {}
        self.interned_universes = {}
        self.interned_expressions = {}

    @staticmethod
    def intern(node, table, interned):
        key = json.dumps(node, sort_keys=True, separators=(",", ":"))
        if key in interned:
            return interned[key]
        index = len(table)
        table.append(node)
        interned[key] = index
        return index

    def universe(self, root):
        stack = [(root, False)]
        while stack:
            index, expanded = stack.pop()
            if index in self.universe_ids:
                continue
            node = self.source.levels[index]
            children = ([node["succ"]] if "succ" in node else
                        node.get("max", node.get("imax", [])))
            if not expanded:
                stack.append((index, True))
                stack.extend((child, False) for child in reversed(children))
                continue
            if "param" in node:
                result = {"param": self.source.names[node["param"]]}
            elif "succ" in node:
                result = {"succ": self.universe_ids[node["succ"]]}
            elif "max" in node or "imax" in node:
                key = "max" if "max" in node else "imax"
                result = {key: [self.universe_ids[child] for child in children]}
            else:
                require(node == {"zero": True}, "unsupported universe")
                result = node
            self.universe_ids[index] = self.intern(result, self.universes,
                                                  self.interned_universes)
        return self.universe_ids[root]

    def expression(self, root):
        stack = [(root, False)]
        while stack:
            index, expanded = stack.pop()
            if index in self.expression_ids:
                continue
            node = self.source.expressions[index]
            children = self.source.children(index)
            if not expanded:
                require(all(child < index for child in children), "non-topological expression")
                stack.append((index, True))
                stack.extend((child, False) for child in reversed(children))
                continue
            if "sort" in node:
                result = {"sort": self.universe(node["sort"])}
            elif "const" in node:
                result = {"const": {"name": self.source.names[node["const"]["name"]],
                                    "us": [self.universe(u) for u in node["const"]["us"]]}}
            elif "app" in node:
                result = {"app": [self.expression_ids[child] for child in children]}
            elif "lam" in node or "forallE" in node:
                key = "lam" if "lam" in node else "forallE"
                result = {key: {"type": self.expression_ids[children[0]],
                                "body": self.expression_ids[children[1]],
                                "binderInfo": node[key]["binderInfo"]}}
            elif "letE" in node:
                result = {"letE": [self.expression_ids[child] for child in children]}
            elif "proj" in node:
                result = {"proj": {"type": self.source.names[node["proj"]["typeName"]],
                                   "index": node["proj"]["idx"],
                                   "value": self.expression_ids[children[0]]}}
            elif "natVal" in node:
                result = {"natVal": str(int(node["natVal"]))}
            else:
                result = node
            self.expression_ids[index] = self.intern(result, self.expressions,
                                                     self.interned_expressions)
        return self.expression_ids[root]


def compare_frozen_snapshot(actual: dict, expected: dict, baseline: str) -> list[dict]:
    """Preserve exact contracts, with one pinned compiler-metadata equivalence.

    Lean's kernel ignores explicit/implicit binder annotations. The two changes
    below are confined to the table parameter of one generated matcher, in its
    type and lambda body. All remaining canonical nodes must still match the
    original snapshot exactly. Public API annotations are not normalized.
    The general dependent forall/lambda equalities are proved in
    Stochastic.Verification.BinderMetadata.
    """
    if actual == expected:
        return []
    pinned = "a5d9ee9cc89b0da0015b4c2b6623aabe1113891c3999ab58f2d4a71d59ad3a03"
    digest = hashlib.sha256(json.dumps(expected, sort_keys=True,
                                      separators=(",", ":")).encode()).hexdigest()
    message = (f"source contract changed in {baseline}: a theorem type or "
               "project model definition differs")
    require(baseline == "contracts-native-laws.json" and digest == pinned, message)
    normalized = copy.deepcopy(actual)
    require(isinstance(normalized.get("expressions"), list)
            and len(normalized["expressions"]) == len(expected["expressions"]), message)
    evidence = []
    for index, kind in [(2938, "forallE"), (2957, "lam")]:
        old = expected["expressions"][index]
        current = normalized["expressions"][index]
        require(set(old) == {kind} and old[kind]["binderInfo"] == "default", message)
        permitted = {kind: {**old[kind], "binderInfo": "implicit"}}
        require(current == permitted, message)
        current[kind]["binderInfo"] = "default"
        evidence.append({"declaration": "Stochastic.CategoricalDigits.Table.Cache.grow.match_1",
                         "expression": index, "kind": kind,
                         "frozen_binder": "default", "current_binder": "implicit",
                         "equivalence": "Lean kernel definitional equality",
                         "proof_module": "Stochastic.Verification.BinderMetadata"})
    require(normalized == expected, message)
    return evidence


def verify_export(path: Path, inventory: dict, baseline: Path | None = None) -> dict:
    graph = ExportGraph(path)
    owned = {entry["id"] for entry in inventory["declarations"]}
    baselines = [baseline] if baseline is not None else [
        ROOT / "scripts/contracts.json", ROOT / "scripts/contracts-v0.4.json",
        ROOT / "scripts/contracts-native-laws.json", ROOT / "scripts/contracts-hutchinson-grid53.json",
        ROOT / "scripts/contracts-sketch-median.json", ROOT / "scripts/contracts-gaussian-native.json",
        ROOT / "scripts/contracts-exponential-laplace.json",
        ROOT / "scripts/contracts-continuous-compiler.json",
        ROOT / "scripts/contracts-moment-invariants.json",
        ROOT / "scripts/contracts-categorical-block.json",
        ROOT / "scripts/contracts-watermarks.json",
        ROOT / "scripts/contracts-library-api.json",
        ROOT / "scripts/contracts-release-review.json",
        ROOT / "scripts/contracts-research.json"]
    amendments = {}
    version_metadata = None
    if baseline is None:
        version_metadata = json.loads((ROOT / "scripts/contracts-version.json").read_text())
        validate_metadata(version_metadata, package_version())
        repair = json.loads((ROOT / "scripts/contracts-release-review-amendments.json").read_text())
        require(set(repair) == {"schema_version", "predecessor_candidate", "review", "amendments"}
                and repair["schema_version"] == 1
                and isinstance(repair["review"], str) and bool(repair["review"].strip())
                and isinstance(repair["amendments"], dict), "unknown release-review amendment format")
        amendments = repair["amendments"]
        require(set(amendments) <= {path.name for path in baselines
                                   if path.name not in {"contracts-release-review.json",
                                                        "contracts-research.json"}},
                "release-review amendment names an unknown predecessor baseline")
    records = []
    protected_headlines = set()
    for current in baselines:
        expected = json.loads(current.read_text())
        require(expected.get("schema_version") == 1, "unknown source-contract format")
        require(isinstance(expected.get("review"), str) and bool(expected["review"].strip()),
                "source-contract provenance is missing")
        amendment = amendments.get(current.name)
        snapshot = amendment["snapshot"] if amendment is not None else expected["snapshot"]
        version_evidence = None
        if version_metadata is not None:
            snapshot, version_evidence = amend_snapshot(
                snapshot, version_metadata, current.name,
                hashlib.sha256(current.read_bytes()).hexdigest(), package_version())
            require(version_evidence is None or amendment is None,
                    "release-version and model amendments overlap")
        headlines = snapshot["headlines"]
        require(len(headlines) == len(set(headlines))
                and protected_headlines.isdisjoint(headlines),
                "duplicate protected theorem headline")
        protected_headlines.update(headlines)
        require(set(headlines) <= set(graph.by_name),
                f"source contract changed in {current.name}: a protected declaration disappeared")
        actual = graph.snapshot(headlines, owned)
        repair_evidence = None
        if amendment is not None:
            repair_evidence = verify_amendment(expected["snapshot"], actual, amendment, current.name,
                                              hashlib.sha256(current.read_bytes()).hexdigest())
            metadata_equivalence = []
        else:
            metadata_equivalence = compare_frozen_snapshot(actual, snapshot, current.name)
        records.append({"baseline": current.name, "headlines": len(actual["headlines"]),
                        "protected_declarations": len(actual["declarations"]),
                        "provenance": expected["review"],
                        "compiler_binder_metadata_equivalence": metadata_equivalence,
                        "predecessor_headlines": len(expected["snapshot"]["headlines"]),
                        "release_review_amendment": repair_evidence,
                        "release_version_metadata_amendment": version_evidence})
    helper_names = {entry["name"] for entry in inventory["compiler_helpers"]}
    public_theorems = {entry["name"] for entry in inventory["declarations"]
                       if entry["kind"] == "theorem"
                       and entry["module"].startswith("Stochastic.")
                       and not entry["name"].startswith("_private.")
                       and entry["name"] not in helper_names}
    public_cli_definitions = {entry["name"] for entry in inventory["declarations"]
                              if entry["kind"] == "definition"
                              and (entry["module"] == "Stochastic.CLI"
                                   or entry["module"].startswith("Stochastic.CLI."))
                              and not entry["name"].startswith("_private.")
                              and entry["name"] not in helper_names}
    if baseline is None:
        require(public_theorems <= protected_headlines,
                "named public library theorem has no frozen source contract")
        require(CLI_REPORT_FUNCTIONS <= public_cli_definitions
                and public_cli_definitions <= protected_headlines,
                "public CLI definition has no frozen source contract")
    return {"passed": True, "reviewed_headlines": sum(r["headlines"] for r in records),
            "named_public_library_theorems": len(public_theorems),
            "protected_named_public_library_theorems": len(public_theorems & protected_headlines),
            "complete_named_public_library_theorem_coverage": public_theorems <= protected_headlines,
            "named_public_cli_definitions": len(public_cli_definitions),
            "protected_named_public_cli_definitions": len(public_cli_definitions & protected_headlines),
            "complete_named_public_cli_definition_coverage": public_cli_definitions <= protected_headlines,
            "protected_cli_report_functions": sorted(CLI_REPORT_FUNCTIONS & protected_headlines),
            "protected_declarations": sum(r["protected_declarations"] for r in records),
            "baselines": records,
            "comparison": "complete canonical expressions and project model definitions"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--freeze-contracts", "--freeze-reviewed", dest="freeze_reviewed",
                        nargs="+", metavar="THEOREM",
                        help="create a new baseline; this does not establish external review")
    parser.add_argument("--provenance", help="required provenance for a new baseline")
    args = parser.parse_args()
    inventory = json.loads(args.inventory.read_text())
    if args.freeze_reviewed:
        require(args.baseline is not None and args.provenance,
                "a new baseline requires an explicit path and truthful provenance")
        graph = ExportGraph(args.export)
        snapshot = graph.snapshot(args.freeze_reviewed,
                                  {entry["id"] for entry in inventory["declarations"]})
        record = {"schema_version": 1,
                  "reference_source_fingerprint": source_fingerprint()["sha256"],
                  "review": args.provenance,
                  "snapshot": snapshot}
        require(not args.baseline.exists(), "refusing to overwrite a reviewed baseline")
        args.baseline.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        print(f"FROZEN SOURCE CONTRACTS: {len(snapshot['headlines'])} headlines, "
              f"{len(snapshot['declarations'])} project declarations")
    else:
        print(json.dumps(verify_export(args.export, inventory, args.baseline)))


if __name__ == "__main__":
    main()
