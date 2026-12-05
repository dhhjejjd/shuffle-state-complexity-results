"""Construct and verify a rational fractional cover on all occupied cells."""
from weights import arcs
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,eye,kron,hstack,csr_matrix

def verify(K,cycles,x,D):
    pts,E=arcs(K,cycles);acc=[0]*len(pts)
    assert all(len(row)==len(E) and all(type(y)==int and y>=0 for y in row) and sum(row)==D for row in x)
    for b,row in enumerate(E):
        for k,S in enumerate(row):
            for t in S:acc[t]+=x[b][k]
    return min(acc)

if __name__=='__main__':
    home=Path(__file__).resolve().parent
    K=np.array([[int(c) for c in l] for l in (home/'candidate70.txt').read_text().splitlines()])
    cycles=json.loads((home/'cycles.json').read_text())
    remain=sorted(set(range(70))-{x for c in cycles for x in c})
    cycles.extend(remain[k:k+2] for k in range(0,len(remain),2))
    pts,E=arcs(K,cycles);n=len(E);m=len(pts)
    rr=[];cc=[]
    for b,row in enumerate(E):
        for k,S in enumerate(row):rr.extend(S);cc.extend([b*n+k]*len(S))
    A=coo_matrix(([-1]*len(rr),(rr,cc)),shape=(m,n*n))
    res=linprog([0]*(n*n)+[-1],A_ub=hstack((A,np.ones((m,1)))),b_ub=np.zeros(m),
                A_eq=hstack((kron(eye(n),np.ones((1,n))),csr_matrix((n,1)))),b_eq=np.ones(n),method='highs-ipm')
    assert res.success
    D=1000000
    raw=res.x[:-1].reshape(n,n)*D;x=np.floor(np.maximum(0,raw)).astype(int)
    for u,row in enumerate(x):
        left=D-row.sum();assert 0<=left<=n
        row[np.argsort(-(raw[u]-row))[:left]]+=1
    x=x.tolist();q=verify(K,cycles,x,D)
    print('minimum coverage',q,D,flush=True)
    if q>=D:(home/'fractional.json').write_text(json.dumps([cycles,x,D],separators=(',',':')))
