#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Collect full, current, native macOS evidence for portable offline replay."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from release_evidence import write_native_bundle
from verification import ROOT, require, source_fingerprint


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--destination',type=Path,default=Path('.lake/verification-evidence'))
    args=parser.parse_args()
    destination=args.destination if args.destination.is_absolute() else ROOT/args.destination
    require(not destination.is_symlink(),'native evidence directory is a symlink')
    record=write_native_bundle(destination,source_fingerprint())
    manifest=destination/'BUNDLE.json'
    require(not manifest.is_symlink(),'native evidence record is a symlink')
    temporary=manifest.with_suffix('.json.tmp')
    require(not temporary.is_symlink(),'native evidence temporary record is a symlink')
    temporary.write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
    temporary.replace(manifest)
    print(json.dumps(record,sort_keys=True))


if __name__=='__main__':
    try:main()
    except (RuntimeError,OSError,ValueError) as error:
        print(f'EVIDENCE COLLECTION FAILED: {error}',file=sys.stderr)
        raise SystemExit(1)
