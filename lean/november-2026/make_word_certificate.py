"""Build candidate palindrome invariants. Lean checks closure and all grammar productions."""
from collections import defaultdict
from itertools import product
from pathlib import Path


def certificate(d):
    edges = set()
    finish = ('f',)
    flags = list(product(range(2), repeat=3))
    for p, s, o in flags:
        start = (p, s, o)
        for b in (0, 1):
            x, y = ('x', p, s, o, b), ('y', p, s, o, b)
            edges.update([(start, b, x), (x, b, y), (y, p, (b, s | b, 1-o))])
        if o != (d == 1):
            continue
        if d == 0:
            tails = [(0, a, p, 0, a, b, a, b, b) for a, b in product(range(2), repeat=2)
                     if s or a or b]
        else:
            tails = [(0, 0, p) + (0,)*d] if s else []
        for w in tails:
            cur = start
            for i, b in enumerate(w):
                suffix = w[i+1:]
                dest = ('tail', suffix) if suffix else finish
                edges.add((cur, b, dest))
                cur = dest
    rest = {x for a,b,c in edges for x in (a,c)} - set(flags)
    names = flags + sorted(rest, key=repr)
    n = len(names)
    es = sorted((names.index(a), b, names.index(c)) for a,b,c in edges)
    relation = {(i,i) for i in range(n)} | {(a,c) for a,b,c in es}
    left, right = defaultdict(list), defaultdict(list)
    for a,b,c in es:
        left[c,b].append(a)
        right[a,b].append(c)
    queue = list(relation)
    while queue:
        a,c = queue.pop()
        for b in (0,1):
            for i in left[a,b]:
                for j in right[c,b]:
                    if (i,j) not in relation:
                        relation.add((i,j))
                        queue.append((i,j))
    rows = [sum(1 << j for j in range(n) if (i,j) in relation) for i in range(n)]
    lines = [f'namespace D{d}',f'abbrev S := Fin {n}', 'def edges : List (Edge S) := [']
    lines += [',\n'.join(f'  ({a}, {str(bool(b)).lower()}, {c})' for a,b,c in es)+']']
    lines += ['def rows : Array Nat := #['+',\n'.join(map(str, rows))+']',
              'def rel (s t : S) := rows[s.val]!.testBit t.val',
              f'def finish : S := {names.index(finish)}',
              'def core (p s o : Bool) : S := ⟨4*p.toNat+2*s.toNat+o.toNat, by',
              '  cases p <;> cases s <;> cases o <;> decide⟩',
              'private theorem inv : Invariant edges rel (core false false false) finish := by',
              '  constructor', '  · decide',
              '  · exact List.all_eq_true.mp (show edges.all (fun e => rel e.1 e.2.2) = true by decide)',
              '  · have h : edges.all (fun e => edges.all (fun f =>',
              '        !(e.2.1 == f.2.1 && rel e.2.2 f.1) || rel e.1 f.2.2)) = true := by decide',
              '    intro e he f hf same yes',
              '    have hh := List.all_eq_true.mp (List.all_eq_true.mp h e he) f hf',
              '    simpa [same,yes] using hh', '  · decide',
              f'theorem noSplit {{x y}} (h : Word {d} false false false (x++y)) : ¬(Pal x ∧ Pal y) :=',
              '  exclude (by decide) (by decide) inv h', '#print axioms noSplit',f'end D{d}']
    return '\n'.join(lines)


if __name__ == '__main__':
    import sys
    with Path(sys.argv[1]).open('x') as f:
        f.write('import Words\nset_option maxRecDepth 100000\nset_option maxHeartbeats 200000000\nnamespace Workings.Words\n')
        for d in range(3):
            f.write(certificate(d)+'\n')
        f.write('end Workings.Words\n')
