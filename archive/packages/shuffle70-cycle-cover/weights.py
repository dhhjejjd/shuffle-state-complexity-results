"""Search weights on a closed row subsystem; accept only a strict integer certificate."""
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def arcs(K,cycles):
    f={x:c[(p+1)%len(c)] for c in cycles for p,x in enumerate(c)}
    pts=[(i,j) for i in f for j in range(K.shape[1]) if K[i,j]]
    ids={p:t for t,p in enumerate(pts)}
    n=K.shape[1]
    return pts,[[sorted({ids[p] for a in f if K[f[a],b] and K[a,k]
                         for p in ((f[a],b),(a,k))}) for k in range(n)] for b in range(n)]

def solve(K,cycles):
    pts,E=arcs(K,cycles);n=len(E);m=len(pts)
    rr=[];cc=[];vv=[]
    for b,row in enumerate(E):
        for k,targets in enumerate(row):
            rr.extend([b*n+k]*(len(targets)+1));cc.extend(targets+[m+b]);vv.extend([1]*len(targets)+[-1])
    mat=coo_matrix((vv,(rr,cc)),shape=(n*n,m+n)).tocsr()
    res=linprog([-1]*m+[1]*n,A_ub=mat,b_ub=np.zeros(n*n),bounds=[(0,1)]*m+[(0,None)]*n,method='highs-ipm')
    if not res.success:raise RuntimeError(res.message)
    w=[int(round(10000*x)) for x in res.x[:m]]
    cap=sum(max(sum(w[t] for t in cell) for cell in row) for row in E)
    print('total, capacity',sum(w),cap,flush=True)
    return [(i,j,p) for (i,j),p in zip(pts,w) if p] if sum(w)>cap else []

if __name__=='__main__':
    home=Path(__file__).resolve().parent
    K=np.array([[int(c) for c in l] for l in (home/'candidate70.txt').read_text().splitlines()])
    cycles=json.loads((home/'cycles.json').read_text())
    used={x for c in cycles for x in c}
    import sys
    if len(sys.argv)>1:
        remaining=sorted(set(range(70))-used)
        cycles+= [remaining[i:i+2] for i in range(0,min(int(sys.argv[1]),len(remaining)),2)]
    w=solve(K,cycles)
    if w:(home/('prices-'+str(2*len(cycles))+'.json')).write_text(json.dumps([cycles,w]))
