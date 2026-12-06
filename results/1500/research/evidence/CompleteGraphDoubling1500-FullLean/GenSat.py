from itertools import combinations
from pathlib import Path
for n in range(6,11):
 edges=list(combinations(range(n),2))
 color=lambda i,j: f"(e.getLsbD {edges.index(tuple(sorted((i,j))))})"
 deg=lambda i: ' + '.join(f'(if {color(i,j)} then 1 else 0)' for j in range(n) if i!=j)
 s='import Std.Tactic.BVDecide\nset_option maxHeartbeats 0\nnamespace DoubledSAT\n'
 for k in ('none','mono','mixed'):
  dd=lambda i: deg(i)+(' + 1' if k=='mono' and i<2 else '')
  # In mixed case e₀ is fixed red and both vertices have total n rather than n-1.
  w=len(edges)
  parts=[]
  for i,j in edges:
   red=lambda i: f'd{i}'
   blu=lambda i: f'( ({n-1+int(k!="none" and i<2)} : BitVec 4) - d{i})'
   parts.append(f'(if {color(i,j)} then {red(i)} != {red(j)} else {blu(i)} != {blu(j)})')
   if (i,j)==(0,1) and k!='none':
    parts.append(color(i,j))
    if k=='mixed': parts.append(f'{blu(i)} != {blu(j)}')
  if k != 'none': parts.append('(d0 < d1)')
  for i in range(0 if k=='none' else 2,n-1):
   parts.append(f'(d{i} < d{i+1})')
  s+=f'def ok{n}{k} (e : BitVec {w}) : Bool :=\n'
  for i in range(n): s+=f'  let d{i} : BitVec 4 := {dd(i)}\n'
  s+='  '+' &&\n  '.join(parts)+'\n\n'
  s+=f'theorem no{n}{k} (e : BitVec {w}) : ok{n}{k} e = false := by\n  unfold ok{n}{k}\n  bv_decide (config := {{ timeout := 30 }})\n\n#print axioms no{n}{k}\n\n'
 s+='end DoubledSAT\n'
 Path(f'SAT{n}.lean').write_text(s)
