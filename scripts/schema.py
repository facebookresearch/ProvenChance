#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Validate published CLI schemas using a hash-pinned standard implementation."""

from __future__ import annotations

from functools import lru_cache
import json
from pathlib import Path
import sys

from verification import ROOT, process, require, sha256

EXPECTED = {"jsonschema": "4.25.1", "attrs": "25.4.0", "referencing": "0.37.0",
            "rpds-py": "0.30.0", "jsonschema-specifications": "2025.9.1",
            "typing-extensions": "4.15.0"}

SCHEMAS = ("output.schema.json", "frontier-output.schema.json", "anytime-output.schema.json",
           "certify-output.schema.json", "sketch-output.schema.json", "bit-trace.schema.json",
           "sr-output.schema.json", "sr-kwise-output.schema.json", "even-output.schema.json",
           "sr-vector-output.schema.json", "categorical-output.schema.json", "dp-laplace-output.schema.json")


@lru_cache(maxsize=1)
def prepare() -> None:
    requirements = ROOT / "scripts/schema-requirements.txt"
    destination = ROOT / ".lake/python-validation"
    marker = destination / "provenchance-lock.sha256"
    digest = sha256(requirements)
    if not marker.is_file() or marker.read_text().strip() != digest:
        result = process([sys.executable, "-m", "pip", "install", "--disable-pip-version-check",
                          "--require-hashes", "--only-binary=:all:", "--no-deps", "--upgrade",
                          "--target", str(destination), "-r", str(requirements)], timeout=600, quiet=True)
        require(result.returncode == 0, f"schema validator installation failed:\n{result.stderr[-3000:]}")
        marker.write_text(digest + "\n")
    sys.path.insert(0, str(destination))
    from importlib.metadata import distributions
    actual = {distribution.metadata["Name"].lower().replace("_", "-"): distribution.version
              for distribution in distributions(path=[str(destination)])}
    require(all(actual.get(name) == version for name, version in EXPECTED.items()),
            "schema validator differs from its pinned dependencies")


@lru_cache(maxsize=32)
def validator(schema: str):
    require(schema in SCHEMAS, "unknown output schema")
    prepare()
    from jsonschema import Draft202012Validator
    document = json.loads((ROOT / "docs" / schema).read_text())
    Draft202012Validator.check_schema(document)
    return Draft202012Validator(document)


def validate(document: dict, schema: str) -> None:
    errors = sorted(validator(schema).iter_errors(document), key=lambda error: str(error.path))
    require(not errors, "CLI output violates the published schema: " +
            (errors[0].message if errors else ""))


if __name__ == "__main__":
    for schema in SCHEMAS:
        validator(schema)
    print(f"API SCHEMAS: all {len(SCHEMAS)} schemas checked by pinned jsonschema 4.25.1", flush=True)
