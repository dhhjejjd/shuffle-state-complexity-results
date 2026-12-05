from pathlib import Path
import json
p=Path(__file__).resolve().parent
K=(p/'candidate70.txt').read_text().splitlines()
cycles=json.loads((p/'cycles.json').read_text())
f={x:c[(a+1)%len(c)] for c in cycles for a,x in enumerate(c)}
N=range(70)
U=[sum(1<<i for i in f if K[i][j]=='1') for j in N]
F=[sum(1<<f[i] for i in f if K[i][j]=='1') for j in N]
B=[sum(1<<i for i in f if K[f[i]][j]=='1') for j in N]
assert all(u&~v for u in U for v in F)
E={(b,j) for b in N for j in N}
while True:
    triples=[(b,j,k) for b,j in E for k in N if (j,k) in E and not U[j]&~(B[b]|F[k])]
    new={(b,j) for b,j,k in triples}&{(j,k) for b,j,k in triples}
    print(len(new))
    lonely=[j for j in N if not any((j,k) in new for k in N)]
    if lonely:print('no outgoing:',lonely);break
    if E==new:raise ValueError('need a Hall subset')
    E=new
