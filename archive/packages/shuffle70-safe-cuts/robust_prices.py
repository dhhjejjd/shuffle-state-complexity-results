"""Replay the row charge after allowing arbitrary collisions on source-zero columns."""
import json
from pathlib import Path
import numpy as np
from dirty_prices import windows

if __name__=='__main__':
    p=Path(__file__).resolve().parent
    K=np.array([[int(c) for c in s] for s in (p/'candidate70.txt').read_text().splitlines()])
    rec=[list(map(int,l.split())) for l in (p/'five-anchors.txt').read_text().splitlines()]
    prices=json.loads((p/'dirty-prices.json').read_text());bounds=[[],[]]
    for (ax,*v),entries in zip(rec,prices,strict=True):
        M=K.T if ax else K;X,H=v[:5],v[5:];w=np.zeros((70,70),dtype=int)
        for i,j,k in entries:w[i,j]=k
        assert np.all(w>=0) and w.sum(1).max()<=10000
        W=windows(M,X,H);keep=(M[X].sum(0)>0)&(M[H].sum(0)>0)
        z=int((M[X].sum(0)==0).sum())
        vals=sorted(min(sum(int(w[i,j]) for i in subset) for subset in W[j]) for j in np.flatnonzero(keep))
        score=sum(vals[:len(vals)-z]);bounds[ax].append((score+9999)//10000)
    print('dirty outside five selected rows for an arbitrary g:',[min(q) for q in bounds])
