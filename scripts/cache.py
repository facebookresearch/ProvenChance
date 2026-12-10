#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Fetch mathlib dependencies imported anywhere in the project's Lean sources."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

from verification import ROOT, checked, lean_code, lean_imports, project_sources, require, source_audit


def mathlib_imports() -> list[str]:
    sources = project_sources()
    source_audit(sources, quiet=True)
    imports: set[str] = set()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = [ROOT / manifest["packagesDir"] / package["name"] /
                (package.get("subDir") or "") for package in manifest["packages"]]
    pending = list(sources)
    visited: set[Path] = set()
    while pending:
        source = pending.pop()
        if source in visited:
            continue
        visited.add(source)
        code = lean_code(source.read_text())
        for name in lean_imports(code):
            if name == "Mathlib" or name.startswith("Mathlib."):
                imports.add(name)
            elif name.split(".")[0] not in {"Init", "Std", "Lean", "LeanExport"}:
                relative = Path(*name.split(".")).with_suffix(".lean")
                candidates = [root / relative for root in [ROOT, *packages]
                              if (root / relative).is_file()]
                require(len(candidates) == 1,
                        f"cannot uniquely resolve imported source {name}; run lake update first")
                pending.append(candidates[0])
    require(imports, "no mathlib imports found in the project sources")
    return sorted(imports)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="list import roots without downloading")
    args = parser.parse_args()
    if not args.list:
        # Resolve the checked-in manifest without updating its revision pins.
        # A clean container has no dependency source trees until Lake fetches them.
        checked(["lake", "env", "python3", "-c", "pass"], timeout=3600)
    imports = mathlib_imports()
    if args.list:
        print("\n".join(imports))
        return
    # Walk non-Mathlib sources by their resolved paths. This includes Mathlib
    # roots imported transitively by FloatLib and PolyFun without asking the
    # Mathlib cache service for downstream project files.
    print(f"CACHE: {len(imports)} Mathlib roots through project and pinned dependency sources", flush=True)
    checked(["lake", "exe", "cache", "get", *imports], timeout=3600)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError) as error:
        print(f"CACHE PREPARATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
