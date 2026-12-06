import pathlib, re, subprocess, os, sys
here=pathlib.Path.cwd()
root=(here/'../../../.tools').resolve()
math=pathlib.Path(os.environ.get('MATHLIB_ROOT',root/'mathlib4'))
lean=pathlib.Path(os.environ.get('LEAN_BIN_DIR',root/'lean-4.19.0-linux/bin'))/'lean'
cache=here/'_extra'
paths=[cache, math/'.lake/build/lib/lean', *sorted((math/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ, LEAN_PATH=':'.join(map(str,paths)))
def go(mod):
    p=pathlib.Path(*mod.split('.')).with_suffix('.olean')
    if any((d/p).exists() for d in paths): return
    src=p.with_suffix('.lean')
    if not (math/src).exists(): return
    inp=(math/src).read_text()
    for name in re.findall(r'^import\s+(\S+)',inp,re.M): go(name)
    out=cache/p
    out.parent.mkdir(parents=True,exist_ok=True)
    print('building',mod,flush=True)
    subprocess.run([str(lean),'-j1','-DElab.async=false','-o',str(out),str(src)],cwd=math,env=env,check=True)
for name in sys.argv[1:]: go(name)
