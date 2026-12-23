"""Arb enclosure for 389a1. Run without -O. No BSD data, L-function, or height library."""
from flint import arb, ctx, fmpz_mat
import flint

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ctx.prec = 5120
pi = arb.pi()
beta = 2 * pi / arb(389).sqrt()


def interval_root(a, b):
    def f(x):
        return 4*x**3 + 4*x**2 - 8*x + 1

    lo, hi = arb(a), arb(b)
    assert f(lo)*f(hi) < 0
    for _ in range(1450):
        mid = (hi + lo)/2
        if f(lo)*f(mid) < 0:
            hi = mid
        else:
            lo = mid
        assert f(lo)*f(hi) < 0
    return lo.union(hi)


def height(x):
    # Homogeneous duplication, rescaled each step by its real maximum.
    a, b = arb(x), arb(1)
    scale = max(abs(a), b)
    total = scale.log()
    a, b = a/scale, b/scale
    for k in range(1, 701):
        u = a**4 + 4*a*a*b*b - 2*a*b**3 + 3*b**4
        v = 4*a**3*b + 4*a*a*b*b - 8*a*b**3 + b**4
        assert u > 0 and v > 0
        assert u > v or v > u or (u-v).is_zero()
        scale = max(u, v)
        total += scale.log()/4**k
        a, b = u/scale, v/scale
    return total + arb(0, arb(17).log()/(3*4**700))


def coefficients(bound):
    # Count points at primes, then use multiplicativity and the Hecke recurrence.
    a = [0, 1]
    for n in range(2, bound+1):
        p = next((j for j in range(2, n) if n % j == 0), n)
        if p == n:
            count = [0]*p
            for y in range(p):
                count[(y*y+y) % p] += 1
            a.append(p - sum(count[(x**3+x*x-2*x) % p] for x in range(p)))
        else:
            a.append(a[p]*a[n//p] - (p*a[n//(p*p)] if n % (p*p) == 0 and p != 389 else 0))
    return a


coeff = [arb(1)]
for j in range(1, 3401):
    coeff.append(-coeff[-1]*j*j/(j+1)**3)


def kernel(x):
    # Integral from one to infinity of exp(-xt) log(t)^2.
    assert 0 < x < 840
    series = arb(0)
    for j in range(3399, -1, -1):
        series = series*x + coeff[j]
    tail = abs(coeff[3400])*x**3400
    return ((x.log()+arb.const_euler())**2 + pi*pi/6)/x - 2*(series + arb(0, tail))


roots = [interval_root(a, b) for a, b in [(-3, -2), (0, 0.5), (0.5, 1)]]
w = pi/(roots[2]-roots[0]).sqrt().agm((roots[2]-roots[1]).sqrt())
hp, hq, hsum = map(height, [0, 1, -2])
reg = hp*hq - ((hsum-hp-hq)/2)**2
assert reg > 0
M = 2600
an = coefficients(M)
assert an[389] == 1
tail = 2*(-beta*(M+1)).exp()/(beta**2*(M+1)*(1-(-beta).exp()))
leading = beta*sum(an[j]*kernel(beta*j) for j in range(1, M+1)) + arb(0, tail)
alpha = leading/(w*reg)
print("python-flint", flint.__version__)
for name, val in [("w", w), ("R", reg), ("L''/2", leading), ("alpha-2", alpha-2)]:
    print(name, val.str(18))
assert abs(alpha-2) < arb(10)**-350
print("Certified |alpha - 2| < 10^-350")

assert all(abs(x) < 1 for x in (hp, hq, (hsum-hp-hq)/2, reg, 2*reg, leading/w))
print("monomials, certified squared length lower bound")


def separation(d, scale, homogeneous=False):
    vals = [hp**i * hq**j * ((hsum-hp-hq)/2)**(m-i-j)
            for m in range(d if homogeneous else 0, d+1)
            for i in range(m+1) for j in range(m-i+1)]
    n = len(vals)
    rows = []
    for i, v in enumerate(vals):
        u = (v*scale+arb(1)/2).floor().unique_fmpz()
        assert u is not None and abs(v*scale-u) < 1
        rows.append([int(i==j) for j in range(n)]+[u])
    B = fmpz_mat(rows)
    U, T = B.lll(transform=True)
    assert abs(T.det()) == 1 and T*B == U
    G = U*U.transpose()
    prev = 1
    bound = None
    for i in range(1,n+1):
        det = fmpz_mat([[G[j, k] for k in range(i)] for j in range(i)]).det()
        q = det//prev
        bound = q if bound is None else min(q, bound)
        prev = det
    print(n, bound)
    return n, bound


for d, homogeneous, B, lower in [(4, False, 10**6, 10**18),
                                 (4, True, 10**18, 10**43),
                                 (6, True, 10**8, 10**23)]:
    n, bound = separation(d, 10**330, homogeneous)
    H = B * (21 if d == 4 else 85)
    assert n*H**2 + ((n+1)*H)**2 < lower < bound
