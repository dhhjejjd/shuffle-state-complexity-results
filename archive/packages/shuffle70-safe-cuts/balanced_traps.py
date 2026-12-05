"""A set of residual columns which would need too many invisible predecessor labels."""
from pathlib import Path
import sys

def trap(K,X,H):
    N=range(70)
    def signs(v):return [sum((K[r][j]=='1')<<k for k,r in enumerate(v)) for j in N]
    s,t=signs(X),signs(H);assert s.count(0)==t.count(0)
    rows=[sum((x=='1')<<j for j,x in enumerate(r)) for r in K]
    S=[sum(1<<j for j in N if s[j]==u) for u in range(32)]
    T=[sum(1<<j for j in N if t[j]==u) for u in range(32)]
    A=[sum(1<<j for j in N if s[j] and not (r&T[s[j]])) for r in rows]
    D=[sum(1<<j for j in N if not t[j] or not (r&S[t[j]])) for r in rows]
    outer=sorted(set(N)-set(X+H));im=sorted(set(N)-set(H))
    for i in outer:
        for d in im:
            if i==d:continue
            supply=(rows[d]&S[0]).bit_count();target=rows[i]&D[d]
            for a in im:
                if a==i:continue
                mask=A[a]&target
                if mask.bit_count()>supply:
                    return a,i,d,[j for j in N if mask>>j&1],supply
    return None

if __name__=='__main__':
    K=Path(sys.argv[1]).read_text().splitlines();out=[]
    for line in Path(sys.argv[2]).read_text().splitlines():
        ax,*v=map(int,line.split())
        w=trap(list(map(''.join,zip(*K))) if ax else K,v[:5],v[5:])
        if w is not None:out.append(f'{line} | {w}')
    Path(sys.argv[3]).write_text('\n'.join(out)+'\n')
    print('certificates',len(out))
