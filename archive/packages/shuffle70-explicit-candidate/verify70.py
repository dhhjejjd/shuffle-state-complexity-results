"""Exact checks of the labeled matrix and its spectral discrepancy certificate."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from build70 import construct, balanced_rows

def verify():
    root = Path(__file__).parent
    raw = (root/'candidate70.txt').read_bytes()
    assert sha256(raw).hexdigest()=='320ace80bac7b35f668dba074990dde8b0b2e96250a55c3168bd6eee18190ddd'
    data = raw.decode('ascii').splitlines()
    assert data == construct() and len(data)==70
    assert all(len(row)==70 and set(row)=={'0','1'} for row in data)
    assert all(data[i][i]=='1' and data[(i+1)%70][i]=='0' for i in range(70))
    lean=(root/'Rigid70.lean').read_text(encoding='utf-8')
    literal=lean.split('def rowBits : Array Nat := #[',1)[1].split(']',1)[0]
    assert list(map(int,literal.split(',')))==[
        sum((b=='1')<<j for j,b in enumerate(row)) for row in data]
    grams=[]
    for family in (data, list(zip(*data))):
        rows=[int(''.join(s),2) for s in family]
        assert all(s.bit_count()==33 for s in rows)
        assert len(set(rows))==70
        gram=[[(x&y).bit_count() for y in rows] for x in rows]
        # Zero-deletion special case: an idempotent partner would force two
        # restricted bipartite graphs to be isomorphic. Use canonical signatures.
        def trace(mask):
            sizes=[(v&mask).bit_count() for v in rows]
            assert sizes.count(0)==1
            labels=[j for j in range(70) if mask>>j&1]
            colors=sorted(tuple(sorted(sizes[k] for k,v in enumerate(rows) if v>>j&1))
                          for j in labels)
            return sorted(sizes),colors
        for x,y in combinations(rows,2):
            assert trace(x&~y)!=trace(y&~x)
        grams.append(gram)
        md=min((x&~y).bit_count() for x in rows for y in rows if x!=y)
        mt=min((x&y&~z).bit_count() for x,y in combinations(rows,2) for z in rows if z not in (x,y))
        fp=len({tuple(sorted(s)) for s in gram})
        print('minimum difference, triple count, distinct fingerprints:', md,mt,fp)
        assert md>=15 and mt>=3
    assert len({tuple(sorted(s)) for s in grams[1]})==70
    # Base-design affine symmetries that fix the deleted label 70. Simultaneous
    # relabeling transports these orbit tests to the final column numbering.
    base=balanced_rows()
    failures=[]
    for m in {i*i%71 for i in range(1,71)}-{1}:
        plus=[(m*(i-70)+70)%71 for i in range(70)]
        minus=[(pow(m,-1,71)*(i-70)+70)%71 for i in range(70)]
        failures.append(sum(plus[j] not in base[plus[i]] and minus[j] not in base[minus[i]]
                            for i,row in enumerate(base) for j in row))
    assert min(failures)>0
    print('34 base-design scalings, minimum number of uncovered cells:', min(failures))
    # Bareiss elimination: at the start of pass k the pivot is the
    # order-(k+1) leading determinant (Sylvester's determinant identity).
    G=grams[0]
    a=[[70*44*(i==j)-70*G[i][j]+1089 for j in range(70)] for i in range(70)]
    prev=1
    for k in range(70):
        p=a[k][k]
        assert p>0
        for i in range(k+1,70):
            for j in range(i,70):
                out,rem=divmod(p*a[i][j]-a[i][k]*a[k][j],prev)
                assert rem==0
                a[i][j]=a[j][i]=out
        prev=p
    print('70 positive leading minors for the squared singular-value bound 44')

if __name__=='__main__':
    verify()
