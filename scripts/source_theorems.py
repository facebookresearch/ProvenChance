# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Count source theorem/lemma commands, separately from generated environment declarations."""

from __future__ import annotations

import json
import re

from verification import ROOT, lean_code, project_sources, require, sha256, source_fingerprint

COMMAND = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<modifiers>(?:(?:private|protected|public|noncomputable)\s+)*)"
    r"(?P<kind>theorem|lemma)\s+(?P<name>[^\s:({]+)"
)
CANDIDATE = re.compile(r"\b(?:theorem|lemma)\s+([^\s:({]+)")
COMMAND_QUOTATION = re.compile(r"`\s*\(\s*command\s*\|")


def commands(text: str) -> list[dict]:
    code = lean_code(text)
    require(COMMAND_QUOTATION.search(code) is None,
            "source theorem counting requires a parser for command quotations")
    matches = list(COMMAND.finditer(code))
    positions = {match.start("name") for match in matches}
    require(all(match.start(1) in positions for match in CANDIDATE.finditer(code)),
            "unrecognized theorem command; source counts must not guess")
    return [{"kind": match["kind"], "written_name": match["name"],
             "explicitly_private": "private" in match["modifiers"].split()}
            for match in matches]


def inventory() -> dict:
    files = []
    for source in project_sources():
        if source.relative_to(ROOT).parts[0] != "Stochastic":
            continue
        declarations = commands(source.read_text())
        files.append({"path": source.relative_to(ROOT).as_posix(), "sha256": sha256(source),
                      "theorem_commands": len(declarations),
                      "explicitly_private_commands": sum(d["explicitly_private"] for d in declarations),
                      "commands": declarations})
    return {"schema_version": 1, "scope": "Stochastic/ library source",
            "counting_unit": "written theorem/lemma commands, including private declarations",
            "source_authored_theorem_commands": sum(f["theorem_commands"] for f in files),
            "explicitly_private_commands": sum(f["explicitly_private_commands"] for f in files),
            "source_fingerprint": source_fingerprint(), "files": files,
            "interpretation": "Source metrics and frozen contracts measure coverage and regressions; "
                              "they do not establish that a statement captures an intended algorithm."}


if __name__ == "__main__":
    result = inventory()
    destination = ROOT / "docs/SOURCE_THEOREMS.json"
    destination.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(f"SOURCE THEOREMS: {result['source_authored_theorem_commands']} written library commands "
          f"({result['explicitly_private_commands']} explicitly private); "
          "environment counts are separate and include compiler-generated declarations")
