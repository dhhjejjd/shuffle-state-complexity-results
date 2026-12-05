"""A fixed double-singular letter satisfying every boundary condition of candidate70."""
from pathlib import Path
import json

def pair(domain,targets,prescribed):
    D=sorted(set(domain)-set(prescribed));T=sorted(set(targets)-set(prescribed.values()))
    assert len(D)==len(T) and set(prescribed)<=set(domain) and set(prescribed.values())<=set(targets)
    if not D:return prescribed.copy()
    # Canonical cyclic offset maximizing moved labels, smallest offset on ties.
    shift=max(range(len(T)),key=lambda s:sum(a!=T[(k+s)%len(T)] for k,a in enumerate(D)))
    return prescribed | {a:T[(k+shift)%len(T)] for k,a in enumerate(D)}

def build(K):
    N=set(range(70));H=[29,42,31,54,57];X=[20,21,49,61,68]
    J={0,4,58};m,c=6,14
    def typ(labels,j):return sum((K[i][j]=='1')<<p for p,i in enumerate(labels))
    g={}
    for u in range(32):
        dom={j for j in N if typ(X,j)==u};tar={j for j in N if typ(H,j)==u}
        fixed={a:b for a,b in ((6,14),(19,6),(67,58)) if a in dom}
        g.update(pair(dom,tar,fixed))
    g[19]=14
    I=N-set(H);f=dict(zip(H,X))
    dom={i for i in I if K[i][c]=='1'}
    tar={i for i in I if K[i][m]=='1'}-{f[i] for i in H if K[i][c]=='1'}
    for G,T in ((dom,tar),(I-dom,I-tar)):
        f.update(pair(G,T,{a:b for a,b in ((2,0),(0,1)) if a in G}))
    assert N-set(f.values())==set(H) and N-set(g.values())=={m} and g[m]==c
    assert any(f[f[i]]!=f[i] for i in N) and any(g[g[j]]!=g[j] for j in N)
    assert {a for a in N if f[a]==0}=={2} and f[0]==1
    for h in H:assert {g[j] for j in N if K[f[h]][j]=='1'}=={j for j in N if K[h][j]=='1'}
    assert {f[i] for i in N if K[i][c]=='1'}=={i for i in N if K[i][m]=='1'}
    occ={(i,j) for i in N for j in N if K[i][j]=='1'}
    safe={(a,b) for a in N for b in N if (f[a],b) in occ and (a,g[b]) in occ}
    reached={(f[a],b) for a,b in safe}|{(a,g[b]) for a,b in safe}
    gap=occ-reached
    assert reached<=occ and all(i not in set(H+X) and j not in {m,c} for i,j in gap)
    assert {j for j in J if (0,j) in gap}=={0,4}
    print('moved labels',sum(f[i]!=i for i in N),sum(g[i]!=i for i in N),'missing occupied cells',len(gap))
    return dict(f=[f[i] for i in range(70)],g=[g[i] for i in range(70)],missed=len(gap))

if __name__=='__main__':
    home=Path(__file__).resolve().parent
    data=build((home/'candidate70.txt').read_text().splitlines())
    (home/'boundary-letter.json').write_text(json.dumps(data,separators=(',',':')))
