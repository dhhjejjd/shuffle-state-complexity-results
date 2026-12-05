"""Replay certificates as sets of cells and check exact labeled coverage by orbit size."""
import json
from collections import Counter
from itertools import permutations
from pathlib import Path

root = Path(__file__).parent
images = [[1 << sum(1 << p[i] for i in range(6) if c >> i & 1)
           for c in range(64)] for p in permutations(range(6))]
keys = set()
counts = Counter()
isolated = 0
maps = Counter()
def cells(cols):
    return {(i,j) for j,c in enumerate(cols) for i in range(6) if c >> i & 1}

for line in (root/'certificates.jsonl').read_text().splitlines():
    record = json.loads(line)
    C,S,f,g = (record[k] for k in ('C','S','f','g'))
    n = len(C)
    assert 7 <= n <= 20 and len(S)==len(g)==n and len(f)==6
    assert all(0<c<64 for c in C+S)
    assert set(f)<=set(range(6)) and set(g)<=set(range(n))
    T,P = cells(C),cells(S)
    assert len(P)<len(T) and {i for i,j in P}==set(range(6))
    assert {(f[i],j) for i,j in P} | {(i,g[j]) for i,j in P} == T
    rows = [{j for r,j in T if r==i} for i in range(6)]
    assert all(a & b != a for j,a in enumerate(C) for k,b in enumerate(C) if j!=k)
    assert all(not a<=b for j,a in enumerate(rows) for k,b in enumerate(rows) if j!=k)
    orbit = {sum(image[c] for c in C) for image in images}
    key = min(orbit)
    assert key not in keys
    keys.add(key)
    counts[n] += len(orbit)
    isolated += any(len(rows[i])==1 and C[j]==1<<i for i,j in T)
    maps[(sum(i!=r for i,r in enumerate(f)),len(set(f)))]+=1
expected = json.loads((root/'labeled_counts.json').read_text())
assert [counts[i] for i in range(21)]==expected
print('Representatives:',len(keys),'isolated:',isolated,'labeled families:',sum(expected))
print('Row maps (moved rows, rank):',dict(maps))
