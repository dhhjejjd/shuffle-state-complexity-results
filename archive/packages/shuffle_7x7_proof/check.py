"""Verify the finite lemma from plain certificates; no SAT solver, no external packages."""
from collections import Counter
from pathlib import Path
import json,sys
from forms import matrices

def require(ok,message):
    if not ok:
        raise ValueError(message)

def cells(rows):
    return {(i,j) for i,v in enumerate(rows) for j in range(v.bit_length()) if v & (1<<j)}

def check_step(target,p,f,g):
    m,n=len(f),len(g)
    require(len(target)==len(p)==m and 2<=m<=n<=7,'dimension')
    require(all(type(x) is int and 0<=x<1<<n for x in (*target,*p)),'mask')
    require(all(type(x) is int and 0<=x<m for x in f) and
            all(type(x) is int and 0<=x<n for x in g),'function')
    T,P=cells(target),cells(p)
    require(len(P)<len(T),'failure of strict descent')
    require({i for i,j in P}==set(range(m)) and {j for i,j in P}==set(range(n)),
            'missing predecessor support')
    require(({(f[i],j) for i,j in P}|{(i,g[j]) for i,j in P})==T,'wrong image')

def elementary(R,n):
    """Construct a missing-corner predecessor, if possible."""
    m=len(R)
    C=[sum(((v>>j)&1)<<i for i,v in enumerate(R)) for j in range(n)]
    for a,A in enumerate(R):
        for b,B in enumerate(R):
            only=A & ~B
            if only.bit_count()!=1:continue
            y=only.bit_length()-1
            for x,D in enumerate(C):
                if (D & ~C[y])!=1<<b or A & (1<<x):continue
                P=list(R)
                P[a]=(A ^ only)|(1<<x)
                P[b]=B ^ (1<<x)
                f=list(range(m));f[a]=b
                g=list(range(n));g[x]=y
                return P,f,g

def main():
    root=Path(__file__).parent
    file=Path(sys.argv[1]) if len(sys.argv)>1 else root/'predecessors.jsonl'
    remaining={}
    for line in file.read_text().splitlines():
        t,p,f,g=json.loads(line)
        key=(len(g),tuple(t))
        require(key not in remaining,'duplicate certificate')
        check_step(t,p,f,g)
        remaining[key]=True
    for m in range(2,8):
        for n in range(m,8):
            counts=Counter()
            for R in matrices(m,n):
                key=(n,R)
                if key in remaining:
                    del remaining[key]
                    counts['file']+=1
                else:
                    w=elementary(R,n)
                    require(w is not None,'uncovered target '+str(key))
                    check_step(R,*w)
                    counts['corner']+=1
            print(f'{m}x{n}: {dict(counts)}',flush=True)
    require(not remaining,'unused certificate')
    print('PASS')
if __name__=='__main__':main()
