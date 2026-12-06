from itertools import combinations
from pathlib import Path
from functools import reduce
sumexp=lambda ls: reduce(lambda tail,item: f'{item} + ({tail})', reversed(ls), '0')
for n in range(6,11):
 edges=list(combinations(range(n),2)); width=len(edges)
 ix=lambda i,j: edges.index(tuple(sorted((i,j))))
 color=lambda i,j: f"(e.getLsbD {ix(i,j)})"
 wt=lambda i,j: f"(if {color(i,j)} then 1 else 0)"
 deg=lambda i: ' + '.join(wt(i,j) for j in range(n) if i!=j)
 s=f'import Graph\nimport SAT{n}\nset_option maxHeartbeats 0\nopen scoped BigOperators\nnamespace Doubled1500\n'
 for k in ('none','mono','mixed'):
  dtotal=lambda i:n-1+int(k!='none' and i<2)
  dd=lambda i: deg(i)+(' + 1' if k=='mono' and i<2 else '')
  gtot=lambda i: f'({dtotal(i)} : BitVec 4)'
  sh=f'NoDoubling g' if k=='none' else f'(∀ i j, g.r i j + g.b i j = totalBound (fun i j : Fin {n} => i.val < 2 ∧ j.val < 2) i j)'
  so='StrictMono (deg g.r)' if k=='none' else '(∀ i j, i < j → (j.val < 2 ∨ 2 ≤ i.val) → deg g.r i < deg g.r j)'
  mode='\n    (hmode : g.r 0 1 = '+('2' if k=='mono' else '1')+')' if k!='none' else ''
  s+=f'''theorem bridge{n}{k} (g : Graph {n}) (h : {sh}) (hs : {so}){mode} : False := by
  let e : BitVec {width} := BitVec.ofBoolListLE [{', '.join(f'decide (0 < g.r {i} {j})' for i,j in edges)}]
'''
  for i,j in edges:
   s+=f'''  have be{i}_{j} : {color(i,j)} = decide (0 < g.r {i} {j}) := by
    rw [BitVec.getLsb_ofBoolListLE]; rfl
  have htot{i}_{j} : g.r {i} {j} + g.b {i} {j} = {1+int(k!='none' and (i,j)==(0,1))} := by
    simpa [totalBound, Fin.ext_iff] using h ({i} : Fin {n}) {j}
'''
   if k!='none' and (i,j)==(0,1):
    s+='  have edge01 : e.getLsbD 0 = true := by simp [be0_1, hmode]\n'
   else:
    s+=f'''  have red{i}_{j} : g.r {i} {j} = {wt(i,j)} := by
    rw [be{i}_{j}]
    by_cases hp : 0 < g.r {i} {j} <;> simp [hp] <;> omega
'''
  for i in range(n):
   red_terms=[]; rewrites=[]
   for j in range(n):
    if i==j:
     red_terms.append(f'g.r {i} {i}'); rewrites.append('g.rdiag'); continue
    if j<i:
     ri,rj=j,i
     rewrites.append(f'g.rsym {i} {j}')
    else:
     ri,rj=i,j
    red_terms.append(f'g.r {i} {j}')
    rewrites.append(f'red{ri}_{rj}' if (k=='none' or (ri,rj)!=(0,1)) else 'hmode')
   s+=f'''  let d{i} : BitVec 4 := {dd(i)}
  have rd{i} : BitVec.ofNat 4 (deg g.r {i}) = d{i} := by
    unfold deg
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change BitVec.ofNat 4 ({sumexp(red_terms)}) = _
    simp only [{', '.join(rewrites)}, Nat.zero_add, Nat.add_zero, BitVec.ofNat_add]
    dsimp only [d{i}]
'''
   if k!='none' and i<2: s+='    rw [edge01]\n    simp only [ite_true, if_pos rfl]\n'
   if k=='mono' and i<2: s+='    rw [show BitVec.ofNat 4 2 = (1 : BitVec 4) + 1 by rfl]\n'
   s+='    simp only [bv_if, BitVec.add_zero, BitVec.zero_add]\n    first | (simp only [BitVec.add_assoc]; done) | ac_rfl\n' # ofNat pushed through ite, need lemma
   if k=='none':
    rhs=f'    exact degree_total_none g h {i}\n'
   else:
    rhs=f'''    have h' : OneDoubling g (0 : Fin {n}) 1 := by
      intro a b
      have ht : totalBound (fun i j : Fin {n} => i.val < 2 ∧ j.val < 2) a b =
        totalBound (pair 0 1) a b := by
          have hf : ∀ a b : Fin {n}, totalBound (fun i j : Fin {n} => i.val < 2 ∧ j.val < 2) a b = totalBound (pair 0 1) a b := by decide
          exact hf a b
      exact (h a b).trans ht
    have ht := degree_total_one g (a:=0) (b:=1) (by decide) h' {i}
    exact ht
'''
   s+=f'''  have sum{i} : deg g.r {i} + deg g.b {i} = {dtotal(i)} := by
{rhs}  have rh{i} : deg g.r {i} < 16 := by omega
  have bh{i} : deg g.b {i} < 16 := by omega
  have bd{i} : {gtot(i)} - d{i} = BitVec.ofNat 4 (deg g.b {i}) := by
    rw [← rd{i}]
    exact total_blue_bitvec sum{i}
'''
  atoms=[]
  for i,j in edges:
   nm=f'atom{i}_{j}'
   atoms.append(nm)
   s+=f'''  have {nm} : (if {color(i,j)} then d{i} != d{j} else ({gtot(i)} - d{i}) != ({gtot(j)} - d{j})) = true := by
    rw [be{i}_{j}]
    by_cases hp : 0 < g.r {i} {j}
    · simp only [hp, decide_true, if_true, bne_iff_ne, ← rd{i}, ← rd{j}]
      exact ofNat4_ne rh{i} rh{j} (g.rlocal _ _ hp)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, bne_iff_ne, bd{i}, bd{j}]
      exact ofNat4_ne bh{i} bh{j} (g.blocal _ _ (by omega))
'''
   if k!='none' and (i,j)==(0,1):
    atoms.append('edge01')
    if k=='mixed':
     atoms.append('extraBlue')
     s+=f'''  have extraBlue : (({gtot(i)} - d{i}) != ({gtot(j)} - d{j})) = true := by
    simp only [bne_iff_ne, bd{i}, bd{j}]
    exact ofNat4_ne bh{i} bh{j} (g.blocal _ _ (by omega))
'''
  ordering=([(0,1)] if k!='none' else [])+[(i,i+1) for i in range(0 if k=='none' else 2,n-1)]
  for i,j in ordering:
   apply_h=f'hs (a := {i}) (b := {j}) (by decide)' if k=='none' else f'hs {i} {j} (by decide) (by decide)'
   atoms.append(f'order{i}')
   s+=f'''  have order{i} : decide (d{i} < d{j}) = true := by
    rw [decide_eq_true_eq, ← rd{i}, ← rd{j}]
    exact deg_lt_bv g rh{i} rh{j} ({apply_h})
'''
  s+=f'  have ok : DoubledSAT.ok{n}{k} e = true := by\n    unfold DoubledSAT.ok{n}{k}\n    simp only [Bool.and_eq_true_iff]\n    exact ' + reduce(lambda x,y: f'⟨{x},{y}⟩',atoms)+'\n'
  s+=f'  rw [DoubledSAT.no{n}{k} e] at ok\n  contradiction\n\n'
 s+='end Doubled1500\n'
 Path(f'Bridge{n}.lean').write_text(s)
