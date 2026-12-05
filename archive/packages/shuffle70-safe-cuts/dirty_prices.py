"""Dual certificates for the support of f in five-anchor mixed letters."""
from pathlib import Path
import json,sys
import numpy as np

def windows(K,X,H):
    n=len(K);bits=1<<np.arange(len(H));s=bits@K[X];t=bits@K[H]
    out=[]
    for j in range(n):
        before=np.flatnonzero(s==t[j]);after=np.flatnonzero(t==s[j])
        # Missing rows are already known dirty. Charge only other rows.
        row=(K[:,j]==1);row[H]=False
        fam=set()
        for b in before:
            for c in after:
                if (b==j)!=(c==j):continue
                fam.add(tuple(np.flatnonzero(row & (K[:,b]==0) & (K[:,c]==0)).tolist()))
        out.append(sorted(fam))
    return out

def find(windows):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    n=len(windows)
    cells=sorted({(i,j) for j,fam in enumerate(windows) for W in fam for i in W})
    idx={v:k for k,v in enumerate(cells)}
    count=len(cells);a=[];b=[];v=[];rhs=[1]*n
    for k,(i,j) in enumerate(cells):a.append(i);b.append(k);v.append(1)
    for j,fam in enumerate(windows):
        for W in fam:
            r=len(rhs);rhs.append(0)
            for i in W:a.append(r);b.append(idx[i,j]);v.append(-1)
            a.append(r);b.append(count+j);v.append(1)
    mat=coo_matrix((v,(a,b)),shape=(len(rhs),count+n)).tocsr()
    sol=linprog([0]*count+[-1]*n,A_ub=mat,b_ub=rhs,bounds=(0,None))
    if not sol.success:raise ValueError(sol.message)
    ans=[];remain=[10000]*n
    for k,(i,j) in enumerate(cells):
        w=min(remain[i],max(0,round(10000*sol.x[k])))
        if w:ans.append([i,j,w]);remain[i]-=w
    return ans

def verify(windows,prices):
    n=len(windows);w=[[0]*n for _ in range(n)]
    for i,j,v in prices:
        assert 0<=i<n and 0<=j<n and type(v)==int and 0<v<=10000 and w[i][j]==0
        w[i][j]=v
    assert all(sum(row)<=10000 for row in w)
    value=sum(min(sum(w[i][j] for i in W) for W in fam) for j,fam in enumerate(windows))
    return (value+9999)//10000

if __name__=='__main__':
    mode,mat,anc,cert=sys.argv[1:]
    K=np.array([[int(c) for c in l] for l in Path(mat).read_text().splitlines()])
    records=[list(map(int,l.split())) for l in Path(anc).read_text().splitlines()]
    if mode=='check':
        out=json.loads(Path(cert).read_text());assert len(out)==len(records)
    else:
        assert mode=='find';out=[]
    bounds=[[],[]]
    for q,r in enumerate(records):
        axis,*v=r;k=len(v)//2
        W=windows(K if axis==0 else K.T,v[:k],v[k:])
        if mode=='find':out.append(find(W))
        bounds[axis].append(verify(W,out[q]))
    if mode=='find':Path(cert).write_text(json.dumps(out,separators=(',',':')))
    for ax,ls in enumerate(bounds):print(ax,'dirty outside H, min/max =',min(ls),max(ls))
