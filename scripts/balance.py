"""Exact-arithmetic lower bound for the root-number matching fraction F.

Python 3 with NumPy for bounded integer arrays. Use 17 or 19 as the largest
twisting prime. All scalar calculations use exact integers or fractions. A
probability returned as an integer denotes a lower bound in units of 1/S.
No random sampling or floating-point rounding is used.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
import sys
import numpy as np

if not __debug__:
    raise SystemExit("Run the certificate without -O or PYTHONOPTIMIZE.")

S = 10**12
J0_MULTIPLIERS = (2, 1, -1, -1)


def sixth(n):
    """Integer sixth root, rounded down."""
    lo, hi = 0, 1
    while hi**6 <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**6 > n:
            hi = mid
        else:
            lo = mid
    return lo


def down(x):
    return (x * S).__floor__()


def u_bounds(p):
    i = sixth(S**6 * p**5)
    return F(i, S), F(i + 1, S)


def evaluate(v, x):
    return sum(a * x**k for k, a in enumerate(v))


def geom(p, a, k, x):
    return F(a, p**k) * x**k / (1 - x/p)


def local(p, x):
    """Generating function I_p(x) of the unnormalized exponent mass."""
    if p == 2:
        v = (4096, 2048, 1024, 0, 512, 128, 192, 96, 48, 8, 4, 2, 21)
        return evaluate(v, x)/8192 + F(5, 2)*geom(2, 1, 13, x)
    if p == 3:
        v = (F(8, 9), F(2, 27), F(2, 81), 0, F(2, 243), F(4, 3**7),
             F(10, 3**8), F(10, 3**9), F(10, 3**10),
             F(4, 3**11), F(4, 3**12), F(4, 3**13), F(148, 3**14))
        return evaluate(v, x) + F(40, 9)*geom(3, 1, 13, x)
    z = F(1, p)
    c = (0, 1, 1, 1-z, 2-z, 2-2*z, 3-2*z, 3-2*z, 3-2*z)
    return (1-z*z + z*(1-z) *
            (evaluate(c, x/p) + (2-2*z)*geom(p, 1, 9, x)))


def parity_mass(p):
    a, b = u_bounds(p)
    even = (local(p, a) + local(p, -a))/2
    odd = (local(p, a) - local(p, -a))/2
    return down(even / local(p, b)), down(odd / local(p, b))


def dyadic():
    u, b = u_bounds(2)
    v = (u**12/512, u**12/2048/(1-u/2), u**2/8 + u**6/64,
         u/8 + u**5/64 + u**7/256 + u**8/512,
         0, (u/16 + u**4/64 + u**7/256)/2,
         (F(1, 16) + u/16 + (u**6+u**7)/512)/4)
    return {j: down(x/local(2, b)) for j, x in enumerate(v) if x}


def good_mult(p, u):
    if p == 3:
        return F(2, 3)+4*u**12/3**11, 4*u**12/3**12/(1-u/3)
    z = F(1, p)
    return 1-z, z*(1-z)**2/(1-u/p)


def odd_profiles(p):
    a, b = u_bounds(p)
    ga, ma = good_mult(p, a)
    gb, mb = good_mult(p, b)
    jump = ((1+a**-2)*gb+(1+a**-1)*mb)/local(p, a)
    return {2: down(ga/local(p, b)), 1: down(ma/local(p, b)),
            0: down((1-jump)/2)}


def character(p, q):
    if p == 2:
        return int(q % 4 == 3)
    if p == 8:
        return int(q % 8 in (3, 5))
    return int(pow(q, (p-1)//2, p) == p-1)


def walsh(v):
    v = list(v)
    h = 1
    while h < len(v):
        for i in range(0, len(v), 2*h):
            for j in range(i, i+h):
                v[j], v[j+h] = v[j]+v[j+h], v[j]-v[j+h]
        h *= 2
    return v


def shifts(P, outside):
    m = 2**len(P)
    v = [S] + [0]*(m-1)
    # For sigma=sign(Delta), P(+)=1/(1+sqrt(3)).
    r = sixth(S**6 * 27)
    real = (down(F(S, S+r+1)), down(F(r, S+r)))
    for q in [-1]+outside:
        bit = sum(character(p, q)<<i for i, p in enumerate(P))
        a, b = real if q == -1 else parity_mass(q)
        assert 0 <= min(a, b) and a+b <= S
        v = [(a*v[l] + b*v[l^bit])//S for l in range(m)]
    return walsh(v)


def primes_upto(n):
    return [i for i in range(2, n+1) if all(i % j for j in range(2, i))]


def lower(last=17, cap=1000, use_dyadic_lemma=True):
    if not 3 <= last <= cap or last >= 23:
        raise ValueError('Require 3 <= last <= cap and last < 23 for the bounded Walsh arrays.')
    ps = primes_upto(last)[1:]
    P = [2, 8]+ps
    m = 2**len(P)
    assert m <= 512 and m*m*S < 2**63
    outside = [q for q in primes_upto(cap) if q > ps[-1]]
    sh = shifts(P, outside)
    weights = [dyadic()] + [odd_profiles(p) for p in ps]
    h = np.arange(m, dtype=np.int64)
    bits = (h[:, None] >> np.arange(len(P))) & 1
    W = 1 - 2*((bits @ bits.T) & 1)
    chi = np.array([[character(p, q) if p != q and q != 8 else 0
                     for p in P] for q in P], dtype=np.int64)
    chi[0, 1] = 0
    comp = (bits @ chi.T) & 1
    # Lower estimates for m_h^(-5/6).
    t0 = {p: [sixth(S**6 // p**(5*d)) for d in range(7)] for p in P}
    results = {j: 0 for j in weights[0]}
    for profile in product(*weights):
        f, *odd = profile
        dy = [0, max(4-f, 0), 6-f, 6-f]
        d = bits * np.array([0, 0]+odd, dtype=np.int64)
        d[:, 0] = np.asarray(dy)[h & 3]
        cross = ((comp*d).sum(axis=1)) & 1
        w = [t0[2][i] for i in dy]
        for p, j in zip(ps, odd):
            w += [x*t0[p][j]//S for x in w]
        order = np.argsort(-np.array(w, dtype=np.int64))
        time = [w[i] for i in order]+[0]
        dt = np.array([time[i]-time[i+1] for i in range(m)], dtype=np.int64)
        fair = sum((1 << (i+2)) for i, j in enumerate(odd) if j)
        if use_dyadic_lemma and f == 1:
            fair |= 3
        mult = [(0 if l & fair else
                 (J0_MULTIPLIERS[l & 3] if use_dyadic_lemma and f == 0 else 2))
                for l in range(m)]
        kernel = [x*y for x, y in zip(sh, mult)]
        values = []
        for e in range(2):
            signs = 1-2*((cross + e*(bits[:, 0]*bits[:, 1])) & 1)
            partial = np.cumsum((W*signs)[:, order], axis=1)
            D = ((h+1-np.abs(partial)) @ dt).tolist()
            vals = walsh(x*y for x, y in zip(walsh(D), kernel))
            values.append(min(vals))
        assert min(values) >= 0
        results[f] += (prod(table[i] for table, i in zip(weights, profile))
                       * min(values))
    unit = 2*m*S**(len(weights)+2)
    print('Largest twisting prime', ps[-1], 'last selected prime', outside[-1] if outside else 'none')
    for j, x in results.items():
        print('dyadic index', j, 'bound in billionths', x*10**9//unit)
    print('total bound in billionths', sum(results.values())*10**9//unit)
    return F(sum(results.values()), unit)


if __name__ == '__main__':
    lower(*map(int, sys.argv[1:]))
