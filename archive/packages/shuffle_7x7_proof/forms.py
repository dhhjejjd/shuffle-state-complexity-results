"""Enumerate sorted representatives; independent of the native certificate search."""
from functools import lru_cache

@lru_cache(None)
def masks(n):
    limit=1<<n
    def order(v):
        return (-v.bit_count(),tuple(-((v>>j)&1) for j in range(n)))
    return tuple(sorted((v for v in range(limit) if 2<=v.bit_count()<n),key=order))

def matrices(m,n):
    pool=masks(n)
    # Columns in the same prefix class must put their next 1s before their 0s.
    allowed={}
    def visit(rows, candidates, blocks):
        if len(rows)==m:
            columns=[sum(((v>>j)&1)<<i for i,v in enumerate(rows)) for j in range(n)]
            if all(2<=c.bit_count()<m for c in columns) and all(
                    (c&d)!=c for j,c in enumerate(columns) for k,d in enumerate(columns) if j!=k):
                yield rows
            return
        if blocks not in allowed:
            allowed[blocks]=set(v for v in pool if all(
                ((v>>start)&((1<<width)-1)) in {(1<<k)-1 for k in range(width+1)}
                for start,width in blocks))
        for k,v in enumerate(candidates):
            if v not in allowed[blocks]:
                continue
            split=[]
            for start,width in blocks:
                ones=((v>>start)&((1<<width)-1)).bit_count()
                if ones:split.append((start,ones))
                if ones<width:split.append((start+ones,width-ones))
            # A common prefix must be completed by pairwise incomparable suffixes.
            # Prune only identical columns that can no longer be separated.
            if len(rows)+1==m and len(split)<n:
                continue
            following=tuple(w for w in candidates[k+1:] if (w&v) not in (w,v))
            if len(following)<m-len(rows)-1:continue
            yield from visit(rows+(v,),following,tuple(split))
    yield from visit((),pool,((0,n),))
