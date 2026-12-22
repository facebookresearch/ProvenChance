# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Amend one isolated release-version literal in immutable source contracts."""

from __future__ import annotations

import copy
import re

from contract_amendments import digest
from verification import require

VERSION_NAME = [{"str": "Stochastic"}, {"str": "CLI"}, {"str": "version"}]
VERSION_BASELINES = {"contracts-release-review.json", "contracts-research.json"}


def validate_metadata(metadata: dict, current_version: str) -> None:
    require(isinstance(metadata, dict) and set(metadata) == {
        "$comment", "schema_version", "review", "declaration", "previous_version",
        "current_version", "baselines"}, "unknown release-version amendment format")
    require(metadata["$comment"] == "# (c) Meta Platforms, Inc. and affiliates."
            and type(metadata["schema_version"]) is int and metadata["schema_version"] == 1,
            "invalid release-version amendment header")
    require(isinstance(metadata["review"], str) and bool(metadata["review"].strip())
            and metadata["declaration"] == VERSION_NAME,
            "release-version amendment must name only Stochastic.CLI.version")
    previous, candidate = metadata["previous_version"], metadata["current_version"]
    pattern = r"[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z]+(?:\.[0-9A-Za-z]+)*)?"
    require(isinstance(previous, str) and isinstance(candidate, str)
            and re.fullmatch(pattern, previous) is not None
            and re.fullmatch(pattern, candidate) is not None
            and previous != candidate and candidate == current_version,
            "release-version amendment disagrees with the package version")
    baselines = metadata["baselines"]
    require(isinstance(baselines, dict) and set(baselines) == VERSION_BASELINES,
            "release-version amendment names an unexpected baseline")
    for entry in baselines.values():
        require(isinstance(entry, dict) and set(entry) == {
            "predecessor_file_sha256", "predecessor_snapshot_sha256"},
            "release-version amendment has an unknown predecessor record")
        require(all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value)
                    for value in entry.values()), "invalid release-version predecessor digest")


def expression_children(node: dict) -> list[int]:
    require(isinstance(node, dict) and len(node) == 1,
            "unknown contract node in release-version amendment")
    kind, value = next(iter(node.items()))
    if kind in {"app", "letE"}:
        return value
    if kind in {"lam", "forallE"}:
        return [value["type"], value["body"]]
    if kind == "proj":
        return [value["value"]]
    require(kind in {"bvar", "sort", "const", "natVal", "strVal"},
            "unsupported contract node in release-version amendment")
    return []


def amend_snapshot(snapshot: dict, metadata: dict, baseline: str,
                   predecessor_file_sha256: str, current_version: str) -> tuple[dict, dict | None]:
    """Return an exact expected snapshot; every other node remains protected.

    The literal must have exactly one reference: the body of the named String
    definition. Shared literals and applications cannot be amended by this rule.
    The caller still compares the entire amended graph with the actual export.
    """
    validate_metadata(metadata, current_version)
    if baseline not in metadata["baselines"]:
        return snapshot, None
    entry = metadata["baselines"][baseline]
    require(predecessor_file_sha256 == entry["predecessor_file_sha256"]
            and digest(snapshot) == entry["predecessor_snapshot_sha256"],
            "release-version predecessor file or snapshot changed")
    declarations = snapshot["declarations"]
    matches = [declaration for declaration in declarations if declaration["name"] == VERSION_NAME]
    require(len(matches) == 1, "release-version definition is absent or duplicated")
    declaration = matches[0]
    expressions = snapshot["expressions"]
    body, type_index = declaration.get("body"), declaration["type"]
    require(declaration["kind"] == "def" and type(body) is int
            and 0 <= body < len(expressions) and type(type_index) is int
            and 0 <= type_index < len(expressions),
            "release-version definition is not a literal String definition")
    require(expressions[type_index] == {"const": {"name": [{"str": "String"}], "us": []}}
            and expressions[body] == {"strVal": metadata["previous_version"]},
            "release-version predecessor type or literal differs")
    require(all(body not in expression_children(node) for node in expressions),
            "release-version literal is shared by an expression")
    for other in declarations:
        require(other["type"] != body, "release-version literal is used as a type")
        require(other is declaration or other.get("body") != body,
                "release-version literal is shared by another definition")
        require(all(rule["rhs"] != body for rule in other["metadata"].get("rules", [])),
                "release-version literal is shared by a recursor rule")
    amended = copy.deepcopy(snapshot)
    amended["expressions"][body] = {"strVal": metadata["current_version"]}
    evidence = {"declaration": "Stochastic.CLI.version", "previous_version": metadata["previous_version"],
                "current_version": metadata["current_version"], **entry,
                "amended_snapshot_sha256": digest(amended), "literal_has_one_body_reference": True,
                "comparison": "Complete canonical graph after replacing only the isolated version literal"}
    return amended, evidence
