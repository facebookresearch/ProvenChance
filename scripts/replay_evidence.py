#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
import argparse,json,sys,tempfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence_replay import extract_verified,replay_export
from verification import ROOT,require


def main():
 parser=argparse.ArgumentParser(description='Replay complete archived logical exports offline with both pinned kernels.')
 parser.add_argument('archive',type=Path)
 parser.add_argument('--sha256',required=True,help='Archive digest from the published release manifest.')
 parser.add_argument('--output',type=Path,help='New directory for actual replay receipts; never overwrites an existing directory.')
 args=parser.parse_args()
 parent=ROOT/'.lake/evidence-replay';parent.mkdir(exist_ok=True)
 if args.output is None:output=Path(tempfile.mkdtemp(prefix='kernel-replay-receipts-',dir=parent))
 else:
  output=args.output
  require(not output.exists() and not output.is_symlink(),'replay output already exists')
  output.mkdir(parents=True)
 with tempfile.TemporaryDirectory(prefix='kernel-replay-input-',dir=parent) as temporary:
  root=Path(temporary);manifest=extract_verified(args.archive,args.sha256,root)
  specifications=manifest['metadata'].get('exports')
  require(isinstance(specifications,list) and bool(specifications),'evidence has no complete logical export replay specifications')
  require(all(isinstance(spec,dict) and isinstance(spec.get('label'),str) for spec in specifications),
          'invalid complete export replay specification')
  require(len({spec['label'] for spec in specifications})==len(specifications),'duplicate replay export label')
  results=[replay_export(root,spec,output/spec['label']) for spec in specifications]
  record={'schema_version':1,'status':'passed','archive_sha256':args.sha256,
   'archived_artifacts':len(manifest['files_sha256']),'exports':results,
   'network_access':'none','fresh_source_correspondence_replayed':False}
  (output/'REPLAY.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
  print('OFFLINE KERNEL REPLAY PASS:',len(results),'complete exports;',output/'REPLAY.json',flush=True)


if __name__=='__main__':
 try:main()
 except (RuntimeError,OSError,ValueError,KeyError,TypeError) as error:
  print('EVIDENCE REPLAY FAILED:',error,file=sys.stderr);raise SystemExit(1)
