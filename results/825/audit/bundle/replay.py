#!/usr/bin/env python3
"""Replay in a fully or partially built Lean 4.19.0 mathlib checkout."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

p = argparse.ArgumentParser()
p.add_argument('mathlib', type=Path)
p.add_argument('lean', type=Path)
p.add_argument('--cpu', type=int)
p.add_argument('--source', type=Path, default=Path(__file__).with_name('Verify825.lean'))
args = p.parse_args()
root = args.mathlib.resolve()
lib = root / '.lake/build/lib/lean'
paths = [lib] + sorted((root / '.lake/packages').glob('*/.lake/build/lib/lean'))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
if hasattr(os, 'sched_getaffinity'):
    chosen = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    os.sched_setaffinity(0, {chosen})
if hasattr(os, 'nice'):
    os.nice(max(0, 15-os.nice(0)))

source = args.source.read_text()
module = 'Mathlib.Analysis.Calculus.LocalExtr.Polynomial'
as_path = lambda m: Path(*m.split('.'))
if f'import {module}\n' in source and not (lib / as_path(module).with_suffix('.olean')).is_file():
    imported, bodies, seen = [], [], set()
    def collect(m):
        if m in seen:
            return
        seen.add(m)
        if not m.startswith('Mathlib.') or (lib / as_path(m).with_suffix('.olean')).is_file():
            imported.append('import ' + m)
            return
        body = (root / as_path(m).with_suffix('.lean')).read_text()
        for name in re.findall(r'^import (\S+)', body, re.M):
            collect(name)
        body = re.sub(r'^import \S+\s*$', '', body, flags=re.M)
        bodies.append('section\n' + body + '\nend')
    collect(module)
    source = source.replace('import '+module, '\n'.join(imported), 1)
    source = source.replace('namespace Audit825', '\n\n'.join(bodies) + '\nnamespace Audit825', 1)
proc = subprocess.run([str(args.lean.resolve()), '-j', '1', '--stdin'],
                      input=source, text=True, env=env)
sys.exit(proc.returncode)
