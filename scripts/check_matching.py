"""Independent finite matching check for Theorem 5.2.

Use direct averaging over cosets instead of Walsh convolution. Compute the
minimum for every profile, both quadratic phases, and every residual shift.
Only NumPy's bounded arrays use fixed-width arithmetic. All divisions of
non-integral weights are rational or directed integer roundings.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
import argparse

import numpy as np

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")

SCALE = 10**12
JUMPS = {0: (0, 4, 6, 6), 1: (0, 3, 5, 5), 2: (0, 2, 4, 4),
         3: (0, 1, 3, 3), 5: (0, 0, 1, 1), 6: (0, 0, 0, 0)}
EXPECTED = {
    17: (89236340, 245495773, 58721314, 85186373, 41225009, 19281470, 539146282),
    19: (90624693, 248965906, 59173501, 85659330, 41104510, 19280730, 544808672),
}


def sixth_root(n):
    """Integer Newton iteration, with an exact final bracket."""
    a = 1 << ((n.bit_length() + 5) // 6)
    while True:
        b = (5*a + n // a**5) // 6
        if b >= a:
            assert a**6 <= n < (a+1)**6
            return a
        a = b


def tilt(p):
    m = sixth_root(p**5 * SCALE**6)
    return Q(m, SCALE), Q(m+1, SCALE)


def mesh(x):
    assert isinstance(x, Q) and x >= 0
    return (SCALE*x.numerator) // x.denominator


def masses(p, u):
    """Sum even and odd powers separately, including the two geometric tails."""
    z = Q(1, p)
    if p == 2:
        coeffs = [Q(k, 8192) for k in
                  (4096, 2048, 1024, 0, 512, 128, 192, 96, 48, 8, 4, 2, 21)]
        tail = 5*z
    elif p == 3:
        coeffs = [Q(8, 9), Q(2, 27), Q(2, 81), 0, Q(2, 243)]
        coeffs += [k*z**(i+7) for i, k in enumerate((4, 10, 10, 10, 4, 4, 4, 148))]
        tail = 40*z**2
    else:
        a = (1, 1, 1-z, 2-z, 2-2*z, 3-2*z, 3-2*z, 3-2*z)
        coeffs = [1-z*z] + [(1-z)*z**(i+2)*b for i, b in enumerate(a)]
        tail = 2*z*(1-z)**2
    odd_start = len(coeffs)
    assert odd_start % 2
    powers = [c*u**j for j, c in enumerate(coeffs)]
    odd_tail = tail*(u*z)**odd_start / (1-(u*z)**2)
    return sum(powers[::2]) + u*z*odd_tail, sum(powers[1::2]) + odd_tail


def weights(p):
    lo, hi = tilt(p)
    upper = sum(masses(p, hi))
    if p == 2:
        u = lo
        numerators = {
            0: u**12 / 512, 1: u**12 / (2048*(1-u/2)),
            2: (8*u**2+u**6)/64, 3: (64*u+8*u**5+2*u**7+u**8)/512,
            5: (16*u+4*u**4+u**7)/512, 6: (32+32*u+u**6+u**7)/2048,
        }
        return {j: mesh(x/upper) for j, x in numerators.items()}

    def good(u):
        return (Q(2, 3) + 4*u**12/3**11) if p == 3 else Q(p-1, p)

    def multiplicative(u):
        top = (4*u**12/3**12) if p == 3 else Q((p-1)**2, p**3)
        return top / (1-u/p)

    lower = sum(masses(p, lo))
    taken = good(hi)*(1+1/lo**2) + multiplicative(hi)*(1+1/lo)
    return {0: mesh((lower-taken)/(2*lower)), 1: mesh(multiplicative(lo)/upper),
            2: mesh(good(lo)/upper)}


def character_mask(q, primes):
    """Coordinates for -4 and 8, then Legendre symbols by enumerating squares."""
    mask = 0 if q == 2 else int(q % 4 == 3) + 2*int(q % 8 in (3, 5))
    for i, p in enumerate(primes, 2):
        if q != p and q % p not in {r*r % p for r in range(1, p)}:
            mask |= 1 << i
    return mask


def shift_law(primes, size, cap):
    t = isqrt(3*SCALE*SCALE)
    pos = Q(SCALE, SCALE + t + 1)
    neg = Q(t, SCALE + t)
    v = [SCALE] + [0]*(size-1)
    for q in [-1] + [p for p in range(primes[-1]+1, cap+1)
                      if all(p % j for j in range(2, isqrt(p)+1))]:
        if q == -1:
            even, odd = mesh(pos), mesh(neg)
        else:
            a, b = tilt(q)
            den = sum(masses(q, b))
            even, odd = (mesh(x/den) for x in masses(q, a))
        assert 0 <= even and 0 <= odd and even+odd <= SCALE
        h = character_mask(q, primes)
        v = [(v[j]*even + v[j ^ h]*odd)//SCALE for j in range(size)]
    assert 0 < sum(v) <= SCALE
    return v


def cosets(free, size, shifts, dyadic):
    """Group the shifts by the bits left after uniform averaging.

    In the j = 0 case retain the full denominator 8 of the dyadic law.
    The common denominator for this distribution is then 8*SCALE.
    """
    reduced = [i for i in range(size) if not (i & free)]
    index = {r: i for i, r in enumerate(reduced)}
    groups = [index[x & ~free] for x in range(size)]
    marginal = [0]*len(reduced)
    for g, weight in zip(groups, shifts):
        marginal[g] += weight
    if dyadic:
        assert free & 3 == 0
        mixed = [sum(marginal[i ^ j]*w for j, w in enumerate((1, 1, 5, 1)))
                 for i in range(len(marginal))]
    else:
        mixed = [8*w for w in marginal]
    assert sum(mixed) == 8*sum(shifts)
    order = np.argsort(groups, kind="stable")
    return order, mixed


def certify(last):
    primes = [p for p in (3, 5, 7, 11, 13, 17, 19) if p <= last]
    size = 4 << len(primes)
    assert size <= 512 and size*size*SCALE < 2**63
    shifts = shift_law(primes, size, 5000)
    h = np.arange(size, dtype=np.int64)
    # Each row is a character indexed by the linear part of the phase.
    parity = np.array([i.bit_count() % 2 for i in range(size)], dtype=np.int16)
    signs = 1-2*parity[h[:, None] & h]
    phases = [parity[h & character_mask(p, primes)] for p in [2] + primes]
    rows = weights(2)
    rest = [weights(p) for p in primes]
    steps = {p: [sixth_root(SCALE**6 // p**(5*d)) for d in range(7)]
             for p in [2] + primes}
    cache = {}
    total = dict.fromkeys(rows, 0)
    nprofiles = 0
    for jumps in product(range(3), repeat=len(primes)):
        free = sum(1 << (i+2) for i, d in enumerate(jumps) if d)
        phase = np.zeros(size, dtype=np.int16)
        for i, d in enumerate(jumps):
            if d == 1:
                phase ^= phases[1+i] * ((h >> (i+2)) & 1).astype(np.int16)
        odd_weight = prod(w[d] for w, d in zip(rest, jumps))
        factors = [steps[p][d] for p, d in zip(primes, jumps)]
        for j, dy in JUMPS.items():
            nprofiles += 1
            mins = []
            # Round down each successive factor on the same mesh as the paper.
            times = [steps[2][d] for d in dy]
            for factor in factors:
                times.extend([x*factor//SCALE for x in times])
            sorted_indices = np.argsort(times, kind="stable")[::-1]
            cuts = np.asarray(times, dtype=np.int64)[sorted_indices]
            lengths = cuts - np.append(cuts[1:], np.int64(0))
            bits = phase ^ (phases[0] * (np.asarray(dy, dtype=np.int16)[h % 4] & 1))
            mask = free | (3 if j == 1 else 0)
            key = (mask, j == 0)
            if key not in cache:
                cache[key] = cosets(mask, size, shifts, j == 0)
            order, marginal = cache[key]
            r = len(marginal)
            for e in range(2):
                vertex = 1-2*(bits ^ (e * (h % 4 == 3)).astype(np.int16))
                # Count positive and negative signs separately. Each prefix
                # contributes twice the smaller count on its time interval.
                positive = ((signs[:, sorted_indices] * vertex[sorted_indices]) > 0)
                plus = positive.cumsum(axis=1, dtype=np.int16)
                minus = np.arange(1, size+1, dtype=np.int16) - plus
                count = 2*np.minimum(plus, minus)
                integral = count.astype(np.int64) @ lengths
                grouped = integral[order].reshape((r, size//r)).sum(axis=1).tolist()
                assert 0 <= min(grouped) and max(grouped) <= size*size*SCALE
                # Python integers here. Neither a second character transform
                # nor floating-point matrix multiplication is used.
                least = min(sum(w*grouped[s ^ i] for i, w in enumerate(marginal))
                            for s in range(r))
                mins.append(least*r)
            total[j] += rows[j]*odd_weight*min(mins)
    unit = 8 * size * SCALE**(len(primes)+3)
    assert nprofiles == 6*3**len(primes)
    raw = tuple(total.values()) + (sum(total.values()),)
    result = tuple(10**9*x//unit for x in raw)
    assert result == EXPECTED[last], (last, result)
    print(f"Twists through {last}. Checked {nprofiles} profiles on {size} vertices.")
    print(f"Rows and total in billionths {result}")
    return Q(raw[-1], unit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", nargs="?", type=int, default=17, choices=(17, 19))
    parser.add_argument("--compare", action="store_true",
                        help="also run the Walsh code and compare the exact fractions")
    args = parser.parse_args()
    direct = certify(args.last)
    if args.compare:
        import balance
        walsh = balance.lower(args.last, 5000)
        if direct != walsh:
            raise SystemExit("The direct and Walsh fractions disagree.")
        print("Exact fractions agree before rounding.")
