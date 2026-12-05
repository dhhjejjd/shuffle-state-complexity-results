from pathlib import Path
import json
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from scipy.optimize import linprog

def windows(K,path):
    n=len(K);power=1<<np.arange(len(path)-1)
    into=power@K[path[1:]];out=power@K[path[:-1]]
    if np.any((into[:,None]&~out[None,:])==0):return None
    p=power[:-1]
    center=p@K[path[1:-1]];before=p@K[path[:-2]];after=p@K[path[2:]]
    ok=(center[:,None,None]&~(after[None,:,None]|before[None,None,:]))==0
    j,b,k=np.ogrid[:n,:n,:n]
    ok&=((j==b)==(j==k))
    return ok

def prune(ok):
    n=len(ok);e=np.ones((n,n),dtype=bool)
    while True:
        w=ok&e.T[:,:,None]&e[:,None,:]
        new=w.any(1)&w.any(2).T
        if np.any(maximum_bipartite_matching(csr_matrix(new))<0):return None
        if np.array_equal(e,new):return w
        e=new

def price(ok):
    n=len(ok);j,b,k=np.where(ok);m=len(j)
    edges=sorted(set(zip(b.tolist(),j.tolist()))|set(zip(j.tolist(),k.tolist())))
    ids={e:i+n for i,e in enumerate(edges)}
    left=np.array([ids[e] for e in zip(b,j)]);right=np.array([ids[e] for e in zip(j,k)])
    a=coo_matrix((np.r_[np.ones(2*m),-np.ones(m)],(np.tile(np.arange(m),3),np.r_[j,left,right])),shape=(m,n+len(edges)))
    r=linprog(np.r_[-np.ones(n),np.zeros(len(edges))],A_ub=a,b_ub=np.zeros(m),bounds=(-1,1),method='highs')
    if not r.success or r.fun>=-1e-7:return None
    z=np.rint(1000000*r.x).astype(int)
    for i in range(n):
        q=j==i
        if q.any():z[i]=min(z[i],min(z[right[q]]-z[left[q]]))
    if sum(z[:n])<=0:return None
    return [z[:n].tolist(),[[b,j,int(z[n+i])] for i,(b,j) in enumerate(edges)]]

if __name__=='__main__':
    from random import Random
    home=Path(__file__).resolve().parent
    K=np.array([[int(c) for c in l] for l in (home/'candidate70.txt').read_text().splitlines()])
    rng=Random(121);found=False
    for trial in range(50):
        P=rng.sample(range(70),26)
        for length in range(19,26):
            path=P[:length];ok=windows(K,path)
            if ok is None:continue
            stable=prune(ok)
            if stable is None:break
            if stable.sum()>9000:continue
            cert=price(stable)
            if cert:
                print(path,len(path)-1,int(stable.sum()),sum(cert[0]),flush=True)
                (home/'certificate.json').write_text(json.dumps([path,*cert],separators=(',',':')))
                found=True;break
        if found:break
    assert found
