# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Inspect exact, explicitly recorded changes to preserved source contracts.

The twelve predecessor files remain immutable. A release-review amendment
pins each predecessor file and complete replacement snapshot and lists every
changed, added and removed model declaration. No comparison ignores a model
body, theorem type, binder annotation or unrecorded change.
"""

from __future__ import annotations

import copy
import hashlib
import json

from verification import require


def digest(value) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                                    separators=(",", ":")).encode()).hexdigest()


def display_name(parts: list[dict]) -> str:
    return ".".join(str(part.get("str", part.get("num"))) for part in parts)


def snapshot_declarations(snapshot: dict) -> dict[str, dict]:
    """Hash structural expressions without depending on their table indices.

    This is a change-reporting helper. Acceptance still compares the complete
    canonical snapshot exactly, rather than replacing the contract by hashes.
    """
    universes, expressions = [], []

    def prior(table: list[str], index: int) -> str:
        require(type(index) is int and 0 <= index < len(table),
                "contract graph is not topologically ordered")
        return table[index]

    for node in snapshot["universes"]:
        require(isinstance(node, dict) and len(node) == 1, "unknown contract universe")
        kind, value = next(iter(node.items()))
        if kind == "succ":
            canonical = {kind: prior(universes, value)}
        elif kind in {"max", "imax"}:
            canonical = {kind: [prior(universes, index) for index in value]}
        else:
            require(kind == "param" or (kind == "zero" and value is True),
                    "unknown contract universe")
            canonical = node
        universes.append(digest(canonical))

    for node in snapshot["expressions"]:
        require(isinstance(node, dict) and len(node) == 1, "unknown contract expression")
        kind, value = next(iter(node.items()))
        if kind == "sort":
            canonical = {kind: prior(universes, value)}
        elif kind == "const":
            require(set(value) == {"name", "us"}, "unknown contract constant")
            canonical = {kind: {"name": value["name"],
                                "us": [prior(universes, index) for index in value["us"]]}}
        elif kind in {"app", "letE"}:
            require(len(value) == (2 if kind == "app" else 3), "unknown contract application")
            canonical = {kind: [prior(expressions, index) for index in value]}
        elif kind in {"lam", "forallE"}:
            require(set(value) == {"type", "body", "binderInfo"}, "unknown contract binder")
            canonical = {kind: {**value, "type": prior(expressions, value["type"]),
                                "body": prior(expressions, value["body"])}}
        elif kind == "proj":
            require(set(value) == {"type", "index", "value"}, "unknown contract projection")
            canonical = {kind: {**value, "value": prior(expressions, value["value"])}}
        else:
            require(kind in {"bvar", "natVal", "strVal"}, "unknown contract expression")
            canonical = node
        expressions.append(digest(canonical))

    declarations = {}
    for declaration in snapshot["declarations"]:
        record = copy.deepcopy(declaration)
        record["type"] = prior(expressions, record["type"])
        if "body" in record:
            record["body"] = prior(expressions, record["body"])
        if "rules" in record["metadata"]:
            for rule in record["metadata"]["rules"]:
                rule["rhs"] = prior(expressions, rule["rhs"])
        key = json.dumps(record["name"], sort_keys=True, separators=(",", ":"))
        require(key not in declarations, "duplicate structural contract declaration")
        declarations[key] = {"name": record["name"], "display_name": display_name(record["name"]),
                             "kind": record["kind"], "sha256": digest(record)}
    return declarations


def declaration_changes(before: dict, after: dict) -> dict:
    old, new = snapshot_declarations(before), snapshot_declarations(after)
    changes = {"changed": [], "added": [], "removed": []}
    for key in sorted(old.keys() | new.keys()):
        previous, current = old.get(key), new.get(key)
        if previous and current and previous["sha256"] == current["sha256"]:
            continue
        entry = {"name": (current or previous)["name"],
                 "display_name": (current or previous)["display_name"]}
        if previous:
            entry["before_sha256"] = previous["sha256"]
        if current:
            entry["after_sha256"] = current["sha256"]
        category = "changed" if previous and current else "added" if current else "removed"
        changes[category].append(entry)
    return changes


def verify_amendment(before: dict, after: dict, entry: dict, baseline: str,
                     predecessor_file_sha256: str) -> dict:
    message = f"source contract changed in {baseline}: release-review amendment differs"
    require(set(entry) == {"predecessor_file_sha256", "predecessor_snapshot_sha256",
                           "snapshot_sha256", "snapshot", "declaration_changes",
                           "retired_generated_headlines", "review"}, message)
    require(isinstance(entry["review"], str) and bool(entry["review"].strip()), message)
    require(entry["predecessor_file_sha256"] == predecessor_file_sha256
            and entry["predecessor_snapshot_sha256"] == digest(before), message)
    require(entry["snapshot_sha256"] == digest(entry["snapshot"])
            and after == entry["snapshot"], message)
    require(entry["declaration_changes"] == declaration_changes(before, after), message)
    require(any(entry["declaration_changes"].values()), "empty release-review amendment")
    retired = entry["retired_generated_headlines"]
    # Every predecessor headline survives this repair. Do not turn the repair
    # format into permission to silently retire a theorem or definition.
    require(retired == [] and after["headlines"] == sorted(before["headlines"]), message)
    return {"review": entry["review"], "predecessor_file_sha256": predecessor_file_sha256,
            "predecessor_snapshot_sha256": entry["predecessor_snapshot_sha256"],
            "snapshot_sha256": entry["snapshot_sha256"],
            "changed_declarations": len(entry["declaration_changes"]["changed"]),
            "added_declarations": len(entry["declaration_changes"]["added"]),
            "removed_declarations": len(entry["declaration_changes"]["removed"]),
            "retired_generated_headlines": retired}
