"""Explicit residual-row obstructions for five-anchor mixed letters."""
from pathlib import Path
import sys
import numpy as np

def check(K,X,H):
    n=len(K);k=1<<len(H);bit=1<<np.arange(len(H))
    s=bit@K[X];t=bit@K[H]
    S=(s[:,None]==np.arange(k)).astype(int)
    T=(t[:,None]==np.arange(k)).astype(int)
    sc=K@S;tc=K@T;total=0;impossible=0; example=None
    ids=np.arange(n);outside=~np.isin(ids,H+X)
    distinct=(ids[:,None]!=ids[None,:])
    for i in ids[outside]:
        # Distinct a,i,d outside the bands, f^{-1}(i)={a}, f(i)=d.
        cells=np.flatnonzero(K[i])
        outgoing_impossible=(tc[:,s[cells]]==0).astype(int)@T[cells]
        incoming_impossible=(sc[:,t[cells]]==0).astype(int)@S[cells]
        valid=distinct & (outside & (ids!=i))[:,None] & (outside & (ids!=i))[None,:]
        fails=np.zeros_like(valid)
        for z in range(k):
            fails|=(outgoing_impossible[:,z,None]>sc[None,:,z])
            fails|=(incoming_impossible[None,:,z]>tc[:,None,z])
        total+=int(valid.sum());impossible+=int((valid&fails).sum())
        if example is None and np.any(valid&fails):
            a,d=map(int,np.argwhere(valid&fails)[0])
            for j in cells:
                if tc[a,s[j]]==0 and sc[d,t[j]]==0:
                    example=(a,int(i),d,int(j))
                    break
    return total,impossible,example

if __name__=='__main__':
    K=np.array([[int(c) for c in s] for s in Path(sys.argv[1]).read_text().splitlines()])
    for l in Path(sys.argv[2]).read_text().splitlines():
        axis,*v=map(int,l.split());k=len(v)//2
        n,e,w=check(K.T if axis else K,v[:k],v[k:])
        print(l,'|',n,e,'|',w,flush=True)
