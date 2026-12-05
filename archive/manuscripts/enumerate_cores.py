"""Enumerate column antichains on six labeled rows, modulo row permutations."""
from itertools import permutations
from pathlib import Path
import json

def families():
    maps = [[sum(1 << p[i] for i in range(6) if c >> i & 1)
             for c in range(64)] for p in permutations(range(6))]
    images = [[1 << c for c in mapping] for mapping in maps]
    level = [()]
    for width in range(1, 21):
        seen = set()
        following = []
        for cols in level:
            base = sum(1 << c for c in cols)
            for c in range(1, 64):
                if any(c & d in (c, d) for d in cols) or base | (1 << c) in seen:
                    continue
                new = tuple(sorted((*cols, c)))
                following.append(new)
                seen.update(sum(row[d] for d in new) for row in images)
        level = following
        if width >= 7:
            for cols in level:
                rows = [sum(1 << j for j,c in enumerate(cols) if c >> i & 1)
                        for i in range(6)]
                if all(a & b != a for i,a in enumerate(rows)
                       for k,b in enumerate(rows) if i != k):
                    yield cols

if __name__ == '__main__':
    values = list(families())
    dest = Path(__file__).with_name('cores.json')
    dest.write_text(json.dumps(values), encoding='utf-8')
    print({k:sum(len(v)==k for v in values) for k in range(7,21)})
