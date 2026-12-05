"""Build the 33-regular labeled candidate and its two prescribed diagonals."""
from hashlib import sha256
from pathlib import Path

def matching(candidate, tag):
    owner = {}
    orders = {i: sorted(js, key=lambda j: sha256(f'{tag}/{i}/{j}'.encode()).digest())
              for i, js in candidate.items()}
    def augment(i, used):
        for j in orders[i]:
            if j in used:
                continue
            used.add(j)
            if j not in owner or augment(owner[j], used):
                owner[j] = i
                return True
        return False
    for i in sorted(candidate):
        if not augment(i, set()):
            raise ValueError(f'No full matching at row {i}')
    return {i: j for j, i in owner.items()}

def balanced_rows():
    n = 70
    residues = {x*x % 71 for x in range(1,71)}
    rows = [{j for j in range(n) if (j-i) % 71 in residues} for i in range(n)]
    heavy = {j for j in range(n) if sum(j in r for r in rows)==35}
    first = matching({i:r & heavy for i,r in enumerate(rows) if len(r)==35},'regular34')
    for i,j in first.items():
        rows[i].remove(j)
    second = matching(dict(enumerate(rows)), 'regular33')
    for i,j in second.items():
        rows[i].remove(j)
    # Break residual symmetries of the underlying quadratic-residue construction.
    # A switch preserves each row sum and each column sum.
    def locally_valid(family, i, k):
        masks=[sum(1 << a for a in block) for block in family]
        for v in (i,k):
            for w in range(n):
                if w==v:
                    continue
                common=masks[v]&masks[w]
                if (masks[v]&~masks[w]).bit_count()<15:
                    return False
                for t in range(n):
                    if t==v or t==w:
                        continue
                    if (common & ~masks[t]).bit_count()<3:
                        return False
                    if ((masks[t]&masks[w]) & ~masks[v]).bit_count()<3:
                        return False
        return True
    attempts = 0
    accepted = 0
    while accepted < 50:
        digest = sha256(f'switch/{attempts}'.encode()).digest()
        attempts += 1
        i,k = digest[0] % n, digest[1] % n
        if i==k:
            continue
        left, right = sorted(rows[i]-rows[k]), sorted(rows[k]-rows[i])
        if not left or not right:
            continue
        j,l = left[digest[2] % len(left)], right[digest[3] % len(right)]
        rows[i].remove(j)
        rows[i].add(l)
        rows[k].remove(l)
        rows[k].add(j)
        cols=[{r for r in range(n) if c in rows[r]} for c in range(n)]
        if locally_valid(rows,i,k) and locally_valid(cols,j,l):
            accepted += 1
        else:
            rows[i].remove(l)
            rows[i].add(j)
            rows[k].remove(j)
            rows[k].add(l)
    return rows

def construct():
    rows = balanced_rows()
    n = len(rows)
    labels = matching({i:r-rows[(i+1)%n] for i,r in enumerate(rows)}, 'cycle')
    return [''.join('1' if labels[j] in r else '0' for j in range(n)) for r in rows]

if __name__=='__main__':
    data = ('\n'.join(construct())+'\n').encode('ascii')
    Path(__file__).with_name('candidate70.txt').write_bytes(data)
    print(sha256(data).hexdigest())
