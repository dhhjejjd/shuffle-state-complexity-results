"""Independent integer verification, without NumPy, SciPy, or the search program."""
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
raw=(p/'candidate70.txt').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='320ace80bac7b35f668dba074990dde8b0b2e96250a55c3168bd6eee18190ddd'
K=raw.decode().splitlines()
cs,x,D=json.loads((p/'fractional.json').read_text())
assert cs[:12]==json.loads((p/'cycles.json').read_text())
assert sorted(a for c in cs for a in c)==list(range(70))
f={a:c[(h+1)%len(c)] for c in cs for h,a in enumerate(c)}
assert all(type(z)==int and z>=0 for row in x for z in row) and len(x)==70
assert all(len(row)==70 and sum(row)==D for row in x)
tot=[]
for i in range(70):
    a=f[i] # f is an involution
    assert f[a]==i
    for j in range(70):
        if K[i][j]=='0':continue
        hits={(j,k) for k in range(70) if K[a][k]=='1'}
        hits.update((b,j) for b in range(70) if K[a][b]=='1')
        tot.append(sum(x[b][k] for b,k in hits))
assert len(tot)==2310 and min(tot)==1021646 and D==1000000
print(len(tot),min(tot),D)
