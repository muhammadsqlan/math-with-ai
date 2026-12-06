"""Replay the archived evidence. Only the supplied derivations are followed."""
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import json, hashlib

ROOT=Path(__file__).resolve().parent
def check():
    data=json.loads((ROOT/"evidence.json").read_text())
    parents,periods,days=data["parent"],data["period"],data["days"]
    edges=[(a,i+1,p) for i,(a,p) in enumerate(zip(parents,periods))]
    assert len(edges)==22 and all(0<=a<b<=22 for a,b,_ in edges)
    incident=[[i for i,(a,b,_) in enumerate(edges) if v in (a,b)] for v in range(23)]
    assert max(map(len,incident))==3
    assert max(sum(Fraction(1,periods[i]) for i in ids) for ids in incident)==Fraction(5,6)
    conflicting=[pair for ids in incident for pair in combinations(ids,2)]
    assert len(days)==17 and all(m>>22==0 for m in days)
    assert all(not(m>>i & m>>j & 1) for m in days for i,j in conflicting)
    nwin=0
    for i,p in enumerate(periods):
        for a in range(18-p):
            nwin+=1
            assert any(m>>i & 1 for m in days[a:a+p])
    clauses=[[-1-t*22-i,-1-t*22-j] for t in range(18) for i,j in conflicting]
    clauses+=[[1+(t+j)*22+i for j in range(p)] for i,p in enumerate(periods) for t in range(19-p)]
    cnf="p cnf 396 823\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses)
    digest=hashlib.sha256(cnf.encode()).hexdigest()
    assert len(clauses)==823 and digest=="8b88e1b827db61df566d8890db451f5e53029edf4620512eb7803c38dd31cb52"
    known={i+1:c for i,c in enumerate(clauses)}
    for row in data["derivations"]:
        k,c,refs=row["id"],row["lits"],row["hints"]
        assert k not in known
        facts={abs(lit):lit<0 for lit in c}
        for r in refs:
            hint=known[r]
            if any(facts.get(abs(x))==(x>0) for x in hint): continue
            absent=[x for x in hint if abs(x) not in facts]
            if not absent: break
            assert len(absent)==1, (k,r,absent)
            y=absent[0]; facts[abs(y)]=y>0
        else: raise AssertionError(f"no conflict deriving {k}")
        known[k]=c
    assert known[1318]==[113] and known[1319]==[114] and known[1324]==[]
    return {"vertices":23,"edges":22,"max_degree":3,"maximum_load":"5/6",
            "17_day_matching_checks":len(days),"17_day_deadline_windows":nwin,
            "18_day_variables":396,"18_day_clauses":len(clauses),
            "checked_deductions":len(data["derivations"]),"final_conflict":[113,114],
            "18_day_dimacs_sha256":digest}
if __name__=="__main__": print(json.dumps(check(),indent=2))
