# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Install hash-pinned reference dependencies and reproduce exact release fixtures."""
from __future__ import annotations

import argparse,json,os
from pathlib import Path
import sys,tempfile
from verification import ROOT,process,require,sha256,source_fingerprint

def prepare() -> dict[str,str]:
    requirements=ROOT/'scripts/native-reference-requirements.txt'
    destination=ROOT/'.lake/python-native-reference'
    marker=destination/'provenchance-lock.sha256'
    digest=sha256(requirements)
    if not marker.is_file() or marker.read_text().strip()!=digest:
        result=process([sys.executable,'-m','pip','install','--disable-pip-version-check',
            '--require-hashes','--only-binary=:all:','--no-deps','--upgrade',
            '--target',str(destination),'-r',str(requirements)],timeout=600,quiet=True)
        require(result.returncode==0,'Pinned native reference installation failed: '+result.stderr[-1800:])
        marker.write_text(digest+'\n')
    from importlib.metadata import distributions
    actual={d.metadata['Name'].lower():d.version for d in distributions(path=[str(destination)])}
    require(actual.get('mpmath')=='1.3.0','Native reference dependency differs from its exact pin')
    return {**os.environ,'PYTHONPATH':str(destination)+os.pathsep+os.environ.get('PYTHONPATH','')}

def verify() -> None:
    fingerprint=source_fingerprint();environment=prepare()
    with tempfile.TemporaryDirectory(prefix='native-reference-',dir=ROOT/'.lake') as directory:
        folder=Path(directory)
        for script,fixture in [
            ('speculative_dual_reference.py','speculative-dual-fixtures.json'),
            ('gaussian_smoothing_reference.py','gaussian-smoothing-fixtures.json'),
            ('gaussian_chosen_reference.py','gaussian-chosen-fixtures.json'),
            ('gumbel_reference.py','gumbel-fixtures.json'),
            ('pixel_smoothing_reference.py','pixel-smoothing-fixtures.json'),
            ('speculative_gumbel_reference.py','speculative-gumbel-fixtures.json'),
            ('speculative_hybrid_reference.py','speculative-hybrid-fixtures.json')]:
            output=folder/fixture
            result=process([sys.executable,'scripts/'+script,'--output',str(output)],
                timeout=300,quiet=True,env=environment)
            require(result.returncode==0,'Independent native reference failed: '+script)
            require(output.read_bytes()==(ROOT/'scripts'/fixture).read_bytes(),
                'Independent native fixture bytes differ: '+fixture)
        for script,module in [
            ('generate_speculative_dual_native.py','StochasticTests/SpeculativeDual.lean'),
            ('generate_gaussian_smoothing_native.py','StochasticTests/GaussianSmoothing.lean'),
            ('generate_gaussian_chosen_native.py','StochasticTests/GaussianChosen.lean'),
            ('generate_gumbel_native.py','StochasticTests/Gumbel.lean'),
            ('generate_pixel_smoothing_native.py','StochasticTests/PixelSmoothing.lean'),
            ('generate_speculative_gumbel_native.py','StochasticTests/SpeculativeGumbel.lean'),
            ('generate_speculative_hybrid_native.py','StochasticTests/SpeculativeHybrid.lean')]:
            output=folder/Path(module).name
            result=process([sys.executable,'scripts/'+script,'--output',str(output)],
                timeout=120,quiet=True,env=environment)
            require(result.returncode==0,'Native fixture renderer failed: '+script)
            require(output.read_bytes()==(ROOT/module).read_bytes(),
                'Rendered Lean differs from its certified public source: '+module)
    require(fingerprint==source_fingerprint(),'Sources changed during independent native reference verification')
    print('NATIVE REFERENCE REGENERATION PASS: 360 dual-key, 60 vector, 32 fixed-class, 48 selected-class, 72 Gumbel, 27 pixel, 160 weighted speculative and 100 DDG fallback references; seven exact public Lean renderers',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prepare',action='store_true',help='install and validate pinned dependencies before offline execution')
    if parser.parse_args().prepare:
        prepare();print('PINNED NATIVE REFERENCE DEPENDENCY PASS',flush=True)
    else:verify()
