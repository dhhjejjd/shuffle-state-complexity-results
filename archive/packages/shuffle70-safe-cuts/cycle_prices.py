"""Find rational short-cycle bounds; all claims are replayable with integer arithmetic."""
from pathlib import Path
import json,sys
import numpy as np

def graph(K,rec):
    axis,*v=rec;k=len(v)//2;M=K.T if axis else K
    s=(1<<np.arange(k))@M[v[:k]];t=(1<<np.arange(k))@M[v[k:]]
    edges=sorted(set(zip(t.tolist(),s.tolist())))
    return edges,[int(((t==a)&(s==b)).sum()) for a,b in edges]

def prices(edges,mults,L):
    from scipy.optimize import linprog
    nxt=[[] for _ in range(32)];cycles=[]
    for p,(a,b) in enumerate(edges):nxt[a].append((b,p))
    def visit(root,a,seen,used):
        for b,p in nxt[a]:
            if b==root:cycles.append(used+[p])
            elif b>root and b not in seen and len(used)+1<L:
                visit(root,b,seen|{b},used+[p])
    for a in range(32):visit(a,a,{a},[])
    if not cycles:return [0]*len(edges)
    coeff=np.zeros((len(cycles),len(edges)))
    for q,cycle in enumerate(cycles):coeff[q,cycle]=-1
    sol=linprog(mults,A_ub=coeff,b_ub=[-len(c) for c in cycles],bounds=(0,None))
    if not sol.success:raise RuntimeError(sol.message)
    raw=np.maximum(0,np.rint(sol.x*1000).astype(int))
    # Repair rounding using exact constraints; the verifier also checks every closed walk.
    for c in cycles:
        diff=1000*len(c)-sum(raw[p] for p in c)
        if diff>0:raw[c[0]]+=diff
    return raw.tolist()

def verify(edges,mults,L,w):
    if len(w)!=len(edges) or any(type(x)!=int or not 0<=x<=100000 for x in w):raise ValueError('invalid prices')
    # Min-plus paths from each start vertex. Detect every negative closed walk of length <=L.
    inf=10**8;dist=np.full((32,32),inf,dtype=np.int64)
    np.fill_diagonal(dist,0)
    for _ in range(L):
        nxt=np.full_like(dist,inf)
        for (a,b),v in zip(edges,w):
            nxt[:,b]=np.minimum(nxt[:,b],dist[:,a]+v-1000)
        if np.diag(nxt).min()<0:raise ValueError('invalid closed-walk bound')
        dist=nxt
    return 70-sum(m*v for m,v in zip(mults,w))//1000

if __name__=='__main__':
    mode,mat,anc,cert=sys.argv[1:]
    K=np.array([[int(c) for c in l] for l in Path(mat).read_text().splitlines()])
    records=[list(map(int,l.split())) for l in Path(anc).read_text().splitlines()]
    lengths=(3,4,5,6,7,8); out=[];bounds=[[],[]]
    if mode=='check':
        out=json.loads(Path(cert).read_text())
        assert len(out)==len(records)
    elif mode!='find':raise ValueError(mode)
    for q,r in enumerate(records):
        e,m=graph(K,r)
        if mode=='find':out.append([prices(e,m,L) for L in lengths])
        assert len(out[q])==len(lengths)
        bounds[r[0]].append([verify(e,m,L,w) for L,w in zip(lengths,out[q])])
    if mode=='find':Path(cert).write_text(json.dumps(out,separators=(',',':')))
    for ax,b in enumerate(bounds):print(ax,'minimum long-label counts',np.min(b,axis=0))
