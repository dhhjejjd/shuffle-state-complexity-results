"""Check the claimed family without trusting the enumerator or the search program."""
from pathlib import Path
from itertools import permutations
from math import comb,factorial
from collections import Counter
import json,sys

def check(condition,message):
    if not condition:
        raise ValueError(message)

n=7
axis=range(n)
perms=list(permutations(axis))
images=[[1<<sum(((x>>i)&1)<<p[i] for i in axis) for x in range(128)] for p in perms]
def cells(t):
    return {(i,j) for i,x in enumerate(t) for j in axis if x>>j&1}
def support(s):
    return {i for i,j in s},{j for i,j in s}
def masks(t):
    check(len(t)==7 and all(type(x) is int and 0<=x<128 for x in t),'mask')
def mapping(f):
    check(len(f)==7 and all(type(x) is int and x in axis for x in f),'function')
classes=Counter()
weights=Counter()
how=Counter()
keys=set()
words=Counter()
for line in Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('paths.jsonl')).read_text().splitlines():
    rec=json.loads(line); t=rec['T'];masks(t)
    S=cells(t)
    cols=[sum(1<<i for i in axis if (i,j) in S) for j in axis]
    ds={c.bit_count() for c in cols}
    check(len(ds)==1 and len(set(cols))==7,'target outside family')
    d=ds.pop()
    orbit={sum(mp[c] for c in cols) for mp in images}
    key=min(orbit)
    check(key not in keys,'duplicate representative')
    keys.add(key)
    classes[d]+=1
    weights[d]+=len(orbit)
    rows,columns=support(S)
    covered=set()
    for w in rec['paths']:
        check(bool(w),'empty path')
        cur=S
        for step in w:
            p,f,g=step['P'],step['f'],step['g']
            masks(p);mapping(f);mapping(g)
            seed=cells(p)
            check(({(f[i],j) for i,j in seed}|{(i,g[j]) for i,j in seed})==cur,'bad transition')
            cur=seed
        rr,cc=support(cur)
        check(bool(cur) and min(len(rr),len(cc))<=6,'not a six-state base')
        covered.update((i,j) for i in rr for j in cc)
        words[len(w)]+=1
    if min(len(rows),len(columns))<=6: how['base']+=1
    elif all((i,j) in covered for i in rows for j in columns):how['paths']+=1
    else:
        check(len(orbit)<factorial(7),'initial pair uncovered and no moving-row symmetry')
        how['orbit lemma']+=1
for d in range(1,7):
    check(weights[d]==comb(comb(7,d),7),'missing orbit for degree '+str(d))
print('classes by column degree',dict(sorted(classes.items())))
print('reduction',dict(how),'path lengths',dict(words))
print('total nonempty labeled matrices with uniform column degree',sum(comb(7,d)**7 for d in range(1,8)))
