"""Deterministic reference construction. Full N=1024 generation is impractical."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb
import argparse

def power2(k):
    return Q(2**k) if k >= 0 else Q(1, 2**(-k))

def pattern(axis, one, zeros):
    """Probability of one 1 and the indicated 0s, conditional on assigned bits."""
    zeros = set(zeros)
    if one in zeros or axis[one] == 0 or any(axis[z] == 1 for z in zeros):
        return Q(0)
    return power2(-int(axis[one] is None) - sum(axis[z] is None for z in zeros))

def witnesses(axes, n):
    total = Q(0)
    def term(i, a, b=None, c=None):
        weight = power2(n // 16)
        for axis in axes:
            p = pattern(axis, i, [a] if b is None else [a, b])
            if b is not None:
                p += pattern(axis, a, [i, c])
            weight *= 1 - p / 2
        return weight
    for i, a in permutations(range(n), 2):
        total += term(i, a)
        for b in range(n):
            for c in range(n):
                if i != b and a != c:
                    total += term(i, a, b, c)
    return total

def overweight(weight, n):
    if n >= 1024:
        return 64 * weight > 37 * n
    return 32 * weight > 19 * n

def high_score(rows, u, v):
    n = len(u)
    groups = {}
    for i in set(range(n)) - set(u):
        groups.setdefault(u[i], []).append(i)
    result = Q(1)
    for a, leaves in groups.items():
        center = list(rows[a])
        free = [j for j in range(n) if center[j] is None]
        subtotal = Q(0)
        for values in product((0, 1), repeat=len(free)):
            for j, x in zip(free, values):
                center[j] = x
            if overweight(sum(center), n):
                continue
            outside = set(range(n)) - {v[j] for j in range(n) if center[j]}
            forced = [rows[i][j] for i in leaves for j in outside]
            if 1 not in forced:
                subtotal += power2(-forced.count(None))
        result *= subtotal * power2(-len(free))
    return result

def good_inverse(u):
    fibers = [[] for _ in u]
    for i, a in enumerate(u):
        fibers[a].append(i)
    return {i: xs[0] for i, xs in enumerate(fibers)
            if len(xs) == 1 and len(fibers[u[i]]) == 1}

def upper_cube_root(x, bits):
    """Least multiple of 2^-bits with cube at least x."""
    low, high = 0, 1 << bits
    target = x.numerator << (3 * bits)
    while low < high:
        mid = (low + high) // 2
        if mid**3 * x.denominator >= target:
            high = mid
        else:
            low = mid + 1
    return Q(low, 1 << bits)

def low_score(rows, u, v, bits):
    success = Q(1)
    cols = good_inverse(v)
    for i, before_i in good_inverse(u).items():
        for j, before_j in cols.items():
            if u[i] == i and v[j] == j:
                continue
            others = {(before_i, v[j]), (u[i], before_j)}
            center = rows[i][j]
            values = [rows[a][b] for a, b in others]
            if center != 0 and 1 not in values:
                success *= 1 - power2(-int(center is None) - values.count(None))
                if not success:
                    return Q(0)
    return upper_cube_root(success, bits)

def score(rows):
    n = len(rows)
    cols = list(zip(*rows))
    bits = 2*n*n.bit_length() + 4*(n*n).bit_length() + 12
    total = Q(0)
    for axes in [rows, cols]:
        for axis in axes:
            t = axis.count(None)
            fixed = axis.count(1)
            total += power2(-t) * sum(comb(t, z) for z in range(t+1)
                                     if overweight(fixed+z, n) or fixed+z <= 1)
        total += witnesses(axes, n)
    for u in product(range(n), repeat=n):
        k = sum(i != a for i, a in enumerate(u))
        if 32*k <= n:
            continue
        for v in product(range(n), repeat=n):
            l = sum(j != b for j, b in enumerate(v))
            if 32*l <= n:
                continue
            cutoff = 18 if n < 1024 and 2*(k+l) <= n else 24
            if cutoff*(n-len(set(u))) >= k+l:
                total += high_score(rows, u, v)
            elif cutoff*(n-len(set(v))) >= k+l:
                total += high_score(cols, v, u)
            else:
                total += low_score(rows, u, v, bits)
    return total

def generate(n):
    if n < 768:
        raise ValueError("The proved construction requires N >= 768.")
    rows = [[None] * n for _ in range(n)]
    rows[0][0] = 1
    for k in range(1, n*n):
        i, j = divmod(k, n)
        rows[i][j] = 0
        zero = score(rows)
        rows[i][j] = 1
        if zero <= score(rows):
            rows[i][j] = 0
    return rows

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    args = parser.parse_args()
    for row in generate(args.size):
        print("".join(map(str, row)))

