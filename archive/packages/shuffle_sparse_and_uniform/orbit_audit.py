"""Adversarial small-case replay of the previous orbit-lifting argument."""
from itertools import permutations
from collections import Counter
n=3
perms=list(permutations(range(n)))
def action(S,p,q):
    return {(p[i],q[j]) for i,j in S}
def step(S,p,q):
    return {(p[i],j) for i,j in S}|{(i,q[j]) for i,j in S}
def check(ok):
    if not ok:raise ValueError('orbit replay failed')
I=tuple(range(n))
def group(S):
    return [(p,q) for p in perms for q in perms if action(S,p,q)==S]
stats=Counter()
for mask in range(1,512):
    T={(i,j) for i in range(n) for j in range(n) if mask>>(3*i+j)&1}
    rows={i for i,j in T};cols={j for i,j in T}
    if 0 not in rows or 0 not in cols:continue
    G=group(T);s=min(i for i,j in T if j==0)
    correction=next(((p,q) for p,q in G if p[0]==s),None) if s else None
    if correction:
        p,q=correction
        U=action(T,tuple(p.index(i) for i in I),I)
        A={0}
        stats['phase correction']+=1
    else:
        U=T
        A={0,s}
    B=group(U)
    for r in sorted({i for i,j in U}):
        orbit={p[r] for p,q in B}
        if not orbit&A:A.add(r)
    P={(i,j) for i,j in U if i in A}
    check(any(i==0 for i,j in P) and any(j==0 for i,j in P))
    while True:
        old=P.copy()
        for p,q in B:
            inv=tuple(q.index(i) for i in I)
            cyclic=P.copy()
            Y=P.copy()
            # 6 is a multiple of every element order in S3 x S3.
            for _ in range(6):
                Y=action(Y,p,q);cyclic|=Y
                P=step(P,p,inv)
            check(P==cyclic)
        if old==P:break
    check(P==U)
    if correction:
        p,q=correction
        P=step(P,p,tuple(q.index(i) for i in I))
    check(P==T)
    stats['legal targets']+=1
print(dict(stats))
