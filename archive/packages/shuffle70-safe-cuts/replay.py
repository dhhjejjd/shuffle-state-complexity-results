"""Independent standard-library verification of the 294 weighted certificates and row counts."""
from pathlib import Path
import ast
import hashlib
import json

def check(cond):
    if not cond:raise ValueError('certificate mismatch')

def indices(mask):
    while mask:
        p=mask & -mask
        yield p.bit_length()-1
        mask-=p

def run():
    home=Path(__file__).resolve().parent
    raw=(home/'candidate70.txt').read_bytes()
    check(hashlib.sha256(raw).hexdigest()=='320ace80bac7b35f668dba074990dde8b0b2e96250a55c3168bd6eee18190ddd')
    mat=raw.decode().splitlines()
    tags=[list(map(int,l.split())) for l in (home/'five-anchors.txt').read_text().splitlines()]
    A=json.loads((home/'dirty-prices.json').read_text())
    B=json.loads((home/'cycle-prices.json').read_text())
    result=(home/'residual-counts.txt').read_text().splitlines()
    traps=(home/'balanced-traps.txt').read_text().splitlines()
    check(len(tags)==len(A)==len(B)==len(result)==len(traps)==294 and len(set(map(tuple,tags)))==294)
    sums=[0,0];dmins=[70,70];cmins=[[70]*6 for _ in range(2)]
    robust=[70,70]
    for q,(ax,*v) in enumerate(tags):
        tab=mat if ax==0 else list(map(''.join,zip(*mat)))
        rows=[sum(1<<j for j,x in enumerate(r) if x=='1') for r in tab]
        X,H=v[:5],v[5:];N=range(70);full=(1<<70)-1
        def types(z):return [sum(1<<p for p,r in enumerate(z) if tab[r][j]=='1') for j in N]
        s,t=types(X),types(H)
        S=[sum(1<<j for j in N if s[j]==u) for u in range(32)]
        T=[sum(1<<j for j in N if t[j]==u) for u in range(32)]
        check([m.bit_count() for m in S]==[m.bit_count() for m in T])
        w=[{} for _ in N];tot=[0]*70
        for i,j,c in A[q]:
            check(type(c)==int and c>0 and i not in w[j] and 0<=i<70 and 0<=j<70)
            w[j][i]=c;tot[i]+=c
        check(max(tot)<=10000)
        score=0;protected=[]
        for j in N:
            opts=[sum(c for i,c in w[j].items() if i not in H and tab[i][j]=='1' and tab[i][b]==tab[i][k]=='0')
                  for b in indices(S[t[j]]) for k in indices(T[s[j]]) if (b==j)==(k==j)]
            cost=min(opts);score+=cost
            if s[j] and t[j]:protected.append(cost)
        dmins[ax]=min(dmins[ax],(score+9999)//10000)
        protected.sort()
        score2=sum(protected[:len(protected)-s.count(0)])
        robust[ax]=min(robust[ax],(score2+9999)//10000)
        htxt,wtxt=traps[q].split('|')
        check(list(map(int,htxt.split()))==tags[q])
        aa,ii,dd,targets,supply=ast.literal_eval(wtxt.strip())
        check(len(set(targets))==len(targets)>supply==(rows[dd]&S[0]).bit_count())
        for jj in targets:
            check(tab[ii][jj]=='1' and s[jj]!=0 and rows[aa]&T[s[jj]]==0)
            check(t[jj]==0 or rows[dd]&S[t[jj]]==0)
        edges=sorted(set(zip(t,s)))
        for z,L in enumerate((3,4,5,6,7,8)):
            price=dict(zip(edges,B[q][z],strict=True))
            check(all(type(c)==int and c>=0 for c in price.values()))
            # Recursively inspect simple type cycles, in contrast to the main min-plus verifier.
            def visit(start,x,seen,cost):
                for y,p in adj[x]:
                    if y==start:check(cost+p>=0)
                    elif y>start and y not in seen and len(seen)<L:
                        visit(start,y,seen|{y},cost+p)
            adj=[[] for _ in range(32)]
            for (x,y),p in price.items():adj[x].append((y,p-1000))
            for u in range(32):visit(u,u,{u},0)
            cmins[ax][z]=min(cmins[ax][z],70-sum(price[key] for key in zip(t,s))//1000)
        fields=result[q].split('|')
        check(list(map(int,fields[0].split()))==tags[q])
        a,i,d,j=ast.literal_eval(fields[2].strip())
        check(tab[i][j]=='1' and not (rows[a]&T[s[j]]) and not (rows[d]&S[t[j]]))
        outside=full ^ sum(1<<r for r in X+H)
        def prep(F,G):
            forced=[sum(F[u] for u in range(32) if not r&G[u]) for r in rows]
            cap=[[(r&m).bit_count() for r in rows] for m in F]
            low=[
                 [sum(1<<i for i,v in enumerate(values) if v<need) for need in range(1+m.bit_count())]
                 for m,values in zip(G,cap)]
            return forced,low
        FA,la=prep(S,T);FD,ld=prep(T,S)
        def masks(forced,low,groups,center,opts):
            reject={}
            for p in indices(opts):
                f=rows[center]&forced[p];m=0
                for u,gr in enumerate(groups):m|=low[u][(f&gr).bit_count()]
                reject[p]=m & (opts^(1<<p))
            return reject
        count=0
        for i in indices(outside):
            opts=outside^(1<<i)
            first=masks(FA,la,T,i,opts);second=masks(FD,ld,S,i,opts)
            for d,others in second.items():
                for a in indices(others):first[a]|=1<<d
            count+=sum(m.bit_count() for m in first.values())
        check(list(map(int,fields[1].split()))==[205320,count])
        sums[ax]+=count
    print('dirty lower bounds',dmins,'long-cycle lower bounds',cmins,'excluded path counts',sums)
    check(dmins==[54,54] and sums==[23414144,27314070])
    check(cmins==[[38,23,7,0,0,0],[34,13,7,0,0,0]])
    check(robust==[32,25])
    letter=json.loads((home/'boundary-letter.json').read_text())
    f,g=letter['f'],letter['g'];N=set(range(70))
    H=N-set(f);M=N-set(g)
    check(H=={29,42,31,54,57} and M=={6})
    check(all(a!=f[a] and a!=g[a] for a in N))
    gap=set()
    for i in N:
        for j in N:
            if mat[i][j]=='1' and not any(f[a]==i and mat[a][g[j]]=='1' for a in N) and not any(g[b]==j and mat[f[i]][b]=='1' for b in N):
                gap.add((i,j))
    check(len(gap)==letter['missed']==562 and {(0,0),(0,4)}<=gap)
    check(all(i not in H|{f[h] for h in H} and j not in M|{g[m] for m in M} for i,j in gap))
    print('arbitrary-column-function traps',len(traps),'robust bounds',robust,'example residual deficit',len(gap))

if __name__=='__main__':run()
