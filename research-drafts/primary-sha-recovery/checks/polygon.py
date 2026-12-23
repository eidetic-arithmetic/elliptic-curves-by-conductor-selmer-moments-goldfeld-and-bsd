"""Exact tests on synthetic presentations, independent of elliptic curve data."""
from itertools import permutations
from random import Random


def zeros(n):
    return [[0] * n for _ in range(n)]


def change_basis(matrix, rng):
    n = len(matrix)
    out = [row[:] for row in matrix]
    for _ in range(3 * n):
        i, j = rng.sample(range(n), 2)
        out[i] = [a + b for a, b in zip(out[i], out[j])]
        for row in out:
            row[i] -= row[j]
    return out


def coefficients(matrix, directions):
    # Leibniz formula with square-zero variables indexed by bit positions.
    n = len(matrix)
    result = [0] * (1 << len(directions))
    for perm in permutations(range(n)):
        inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        terms = {0: (-1)**inv}
        for i, j in enumerate(perm):
            nxt = {}
            for mask, value in terms.items():
                if matrix[i][j]:
                    nxt[mask] = nxt.get(mask, 0) + value * matrix[i][j]
                for h, v in enumerate(directions):
                    bit = 1 << h
                    if mask & bit or not v[i] * v[j]:
                        continue
                    nxt[mask | bit] = nxt.get(mask | bit, 0) + value * v[i] * v[j]
            terms = nxt
        for mask, value in terms.items():
            result[mask] += value
    return result


def valuation(x, p):
    v = 0
    if not x:
        return float("inf")
    while x % p == 0:
        v += 1
        x //= p
    return v


def check(p, n, exps, alternating, scramble):
    mat = zeros(n)
    if alternating:
        for i in range(0, len(exps), 2):
            mat[i][i+1] = p**exps[i]
            mat[i+1][i] = -mat[i][i+1]
    else:
        for i, b in enumerate(exps):
            mat[i][i] = p**b
    rng = Random(1257)
    if scramble:
        mat = change_basis(mat, rng)
    minima = [float("inf")] * (n+1)
    r = n-len(exps)
    vertices = [j for j in range(r, n+1)
                if j in (r, n) or exps[n-j-1] < exps[n-j]]
    for trial in range(100):
        vs = [[int(i == j) if trial == 0 else rng.randrange(p)
               for j in range(n)] for i in range(n)]
        for mask, c in enumerate(coefficients(mat, vs)):
            j = mask.bit_count()
            v = valuation(c, p)
            assert (not c) if j < r else v >= sum(exps[:n-j])
            if alternating and not scramble and (n-j) % 2:
                assert c == 0
            minima[j] = min(v, minima[j])
        if all(minima[j] == sum(exps[:n-j]) for j in vertices):
            break
    else:
        raise AssertionError("No witnesses at some vertices")
    print(p, n, exps, alternating, scramble, minima[r:], vertices)


for prime in (2, 3, 5):
    check(prime, 4, [2, 2], True, False)
    check(prime, 5, [1, 1, 3, 3], True, False)
    check(prime, 5, [1, 1, 3, 3], True, True)
    check(prime, 5, [1, 2, 3, 4], False, True)
