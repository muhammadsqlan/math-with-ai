"""Rebuild the private Lean proofs from source with only the pinned standard library."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import uuid

MODULES = [
    'Counting','Circular','Words','WildWords','Reflections','WildCuts','WildLift',
    'Independent','NineSearch','Iso',
    *[f'Catalogue{n}' for n in range(1,9)],'AllLinks','Frame','NinePoint',
    'Ladder','LadderCensus','SixWindows','LadderWitness',
    'Layout','CyclicGraph','CyclicSize','RoundRobin','FourSet','RowProfiles','FanBounds','WitnessCounts',
]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', default=shutil.which('lean'))
    parser.add_argument('--out', type=Path, help='Fresh directory for objects and receipt')
    opts = parser.parse_args()
    if not opts.lean:
        parser.error('Supply --lean with a Lean 4.24.0 executable')
    tool = Path(opts.lean).resolve()
    version = subprocess.check_output([str(tool),'--version'], text=True).strip()
    if 'version 4.24.0,' not in version:
        parser.error('Expected Lean 4.24.0; found '+version)
    src = Path(__file__).resolve().parent
    build = (opts.out or src / ('replay-'+uuid.uuid4().hex[:12])).resolve()
    build.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=str(build))
    receipt = {'toolchain':version,'started_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
               'modules':[]}
    for module in MODULES:
        path = src / (module+'.lean')
        data = path.read_bytes()
        if re.search(rb'(?m)^\s*(?:axiom|unsafe|sorry|admit)\b', data):
            raise ValueError('Unexpected declaration or placeholder in '+path.name)
        result = subprocess.run([str(tool),'-t0','-o',str(build / (module+'.olean')),path.name],
                                cwd=src, env=env, capture_output=True, text=True)
        output = result.stdout+result.stderr
        with (build / (module+'.log')).open('x') as f:
            f.write(output)
        if result.returncode or 'sorryAx' in output or 'error:' in output or 'warning:' in output:
            print(output,flush=True)
            raise SystemExit(f'Proof build failed in {module}')
        receipt['modules'].append({'source':path.name,'sha256':hashlib.sha256(data).hexdigest(),
                                   'exit_code':result.returncode,'lean_output':output.strip()})
        print(module, 'passed',flush=True)
    receipt['finished_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
    with (build / 'RECEIPT.json').open('x') as f:
        json.dump(receipt,f,indent=2)
        f.write('\n')
    print('All sources passed. Receipt:', build / 'RECEIPT.json',flush=True)

if __name__ == '__main__':
    main()
