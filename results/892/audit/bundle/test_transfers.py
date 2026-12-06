import itertools, random, collections, math
R=random.Random(892)
def profile(n,p,q):
    options=collections.defaultdict(list)
    for h in range(n+1):
        for l in range(n-h+1):
            if h+l: options[p*h+q*l].append((h,l))
    T=R.choice(sorted(options))
    rows=[]
    for _ in range(3):
        h,l=R.choice(options[T])
        row=[p]*h+[q]*l+[0]*(n-h-l);R.shuffle(row);rows.append(row)
    return [v for v in zip(*rows) if max(v)]
def verify(G,p,q):
    n=len(G); W=sum(map(max,G));T=sum(v[0] for v in G)
    assert all(sum(v[h] for v in G)==T for h in range(3))
    states={(0,0):()}
    for v in G:
        nxt={};a=max(v)
        for (x,y),path in states.items():
            for i in range(3):
                if v[i]!=a:continue
                dest=(x+(a if i==0 else 0), y+(a if i==1 else 0))
                if dest not in nxt:nxt[dest]=path+(i,)
        states=nxt
    f=list(states[min(states,key=lambda u:u[0]**2+u[1]**2+(W-sum(u))**2)])
    def view():
        a=[[0]*3 for _ in range(3)];b=[[0]*3 for _ in range(3)]
        for gi,v in enumerate(G):
            k=f[gi]
            for h in range(3):a[h][k]+=v[h];b[h][k]=max(b[h][k],v[h])
        s=[a[i][i] for i in range(3)]
        return s,a,{(i,j) for i in range(3) for j in range(3) if a[i][j]-b[i][j]>s[i]}
    s,a,es=view(); orig=list(s);ends=sorted({h for h,j in es},key=lambda h:s[h])
    if not ends: tag="optimal"
    elif len(ends)==1:
        i=ends[0]; donors=set()
        while es:
            possible=[j for x,j in es if x==i]
            if not possible:break
            j=max(possible,key=lambda j:a[i][j]);k=3-i-j
            g=min([g for g,v in enumerate(G) if f[g]==j and v[i]>0],key=lambda g:G[g][k])
            assert G[g][i]==q and G[g][j]==p
            f[g]=i;donors.add(j);s,a,es=view()
        tag="one-"+str(len(donors))
    else:
        assert len(ends)==2
        i,j=ends;k=3-i-j
        assert (j,k) in es and (i,k) in es
        tag="chain" if (i,j) in es else "two"
        pool={g for g,v in enumerate(G) if f[g]==k and (v[i] or v[j])}
        while pool:
            elig=[h for h in ends if s[h]+q<len(pool)*q and any(G[g][h]>0 for g in pool)]
            if not elig:break
            h=min(elig,key=lambda h:s[h]);g=next(g for g in sorted(pool) if G[g][h]>0)
            assert G[g][h]==q and G[g][k]==p
            pool.remove(g);f[g]=h;s,a,es=view()
    assert not es and 6*sum(s)>=5*W,(G,p,q,orig,f,s,es,W)
    return tag
total=collections.Counter()
for p,q in ((3,2),(5,3),(7,4),(9,5),(2,1),(5,2),(8,3)):
    for n in range(2,18):
        for k in range(40):
            total[verify(profile(n,p,q),p,q)]+=1
    if p<2*q:
        G=[(p,0,0)]*((p-q)**2)+[(q,p,0)]*(p*(p-q))+[(q,q,p)]*(p*p)
        total[verify(G,p,q)]+=1
    for mult in (1,3,6):
        for choices in itertools.combinations(itertools.product((0,q,p),repeat=3),2):
            a,b=choices
            if min(max(a),max(b))==0:continue
            for x in range(1,6):
                for y in range(1,6):
                    if math.gcd(x,y)!=1 or len(set(x*e+y*f for e,f in zip(a,b)))!=1:continue
                    total[verify([a]*(x*mult)+[b]*(y*mult),p,q)]+=1
print(dict(total),sum(total.values()))
