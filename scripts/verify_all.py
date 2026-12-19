"""Reproducibility and algebraic identity verifier for the manuscript.

Checks selected finite identities and numerical estimates cited in the paper.

1. Exact integer/rational verification of the dyadic j = 0 discriminant
   congruence (Lemma 5.3) by exhaustive enumeration mod 2^11, exact Walsh
   multipliers (2, +1, -1, -1), and the certified root-number matching lower
   bound F >= 0.539146282 > 0.539 via balance.lower(17, 5000), together with
   all downstream rank (< 0.89), full BSD (> 5/6), rank-0 (> 20%), and
   rank-1 (> 25%) bounds (Theorems D, 5.1, and 5.2).
2. Exact rational verification of the local Euler-factor normalization
   I_p(1) = 1 - p^-10 for p = 2, 3, and odd primes p <= 19, plus floating-point
   verification of the archimedean sign volume ratio
   vol(Omega_-)/vol(Omega_+) = sqrt(3).
3. Exact rational verification of the 5-Selmer first-moment rank and corank
   bounds (Corollary 3.2).
4. Exact verification of all seven columns of the local G_2(Q_p)-orbit table
   in Lemma 4.9 against |E[2](Q_p)|.
5. Exact non-tautological verification of the C_3 Grassmannian tuple-count
   minus Hermitian-codimension identity and D_0-saving in Lemma 6.27 directly
   from the combinatorial definitions on the sampled tuples (w, h, b, a, v).
6. Exact checks through r = 11 of the polynomial bounds yielding c_infty/2,
   c_infty, 1/6, and 5/12 in Theorems 7.1 and 7.2 (plus a numerical check of Euler's product
   identity for c_infty), and exact verification of the alternating-matrix
   identity, Cauchy-Schwarz P(c = 0) >= 1/81 bound, and proportion chain
   1/81 -> 1/243 > 1/300 -> 1/700 -> 1/1500 in Lemma 7.11 and Theorem 7.6.
"""
from fractions import Fraction
import math
import balance

if not __debug__:
    raise SystemExit("Run the verifier without -O or PYTHONOPTIMIZE.")


def verify_dyadic_j0_and_matching():
    print("=== 1. Exact Dyadic j = 0 Law & Root-Number Matching (P <= 17, cap = 5000) ===")
    # Lemma 5.3, j = 0. Count both good-reduction branches in the
    # same residue space. B = 2 (mod 8) belongs to the f_2 = 4 branch.
    modulus = 2**11
    counts_c1 = {1: 0, 3: 0, 5: 0, 7: 0}
    counts_c2 = counts_c1.copy()
    for A in range(1, modulus, 2):
        for B in range(6, modulus, 8):
            delta = -16 * (4 * A**3 + 27 * B**2)
            if delta % 8192 == 4096:  # v_2(Delta) = 12
                counts_c1[(delta // 4096) % 8] += 1
    for A in range(0, modulus, 16):
        for B in range(16, modulus, 64):  # B = 16b with b = 1 (mod 4)
            delta = -16 * (4 * A**3 + 27 * B**2)
            assert delta % 8192 == 4096
            counts_c2[(delta // 4096) % 8] += 1
    assert counts_c1 == {1: 1024, 3: 1024, 5: 1024, 7: 1024}, counts_c1
    assert counts_c2 == {1: 0, 3: 0, 5: 4096, 7: 0}, counts_c2
    assert sum(counts_c1.values()) == sum(counts_c2.values()) == 4096

    # Derive the j = 0 law from the counts before comparing with the
    # proposed probabilities. The two bits encode chi_-4 and chi_8.
    total = sum(counts_c1.values()) + sum(counts_c2.values())
    probs = {}
    for u in counts_c1:
        bits = (int(u % 4 == 3), int(u in (3, 5)))
        assert bits == (balance.character(2, u), balance.character(8, u))
        probs[bits] = Fraction(counts_c1[u] + counts_c2[u], total)
    assert probs == {
        (0, 0): Fraction(1, 8),
        (1, 0): Fraction(1, 8),
        (0, 1): Fraction(5, 8),
        (1, 1): Fraction(1, 8),
    }
    walsh_doubled = []
    for k2 in (0, 1):
        for k1 in (0, 1):
            val = sum(
                p * ((-1) ** (k1 * z1 + k2 * z2))
                for (z1, z2), p in probs.items()
            )
            walsh_doubled.append(2 * val)
    assert walsh_doubled == [2, 1, -1, -1], f"Walsh mismatch: {walsh_doubled}"
    assert tuple(walsh_doubled) == balance.J0_MULTIPLIERS
    print("Dyadic j = 0, mod 2^11. Counts at residues 1, 3, 5, and 7:",
          tuple(counts_c1.values()), tuple(counts_c2.values()))
    print("Exact doubled Walsh multipliers for (1/2)Unif + (1/2)delta_(0,1): (2, +1, -1, -1).")

    f_exact = balance.lower(17, 5000)
    f_bill = int(f_exact * 10**9)
    print(f"Exact matching certificate F >= {f_bill} * 10^-9 (rounded down).")
    assert f_exact > Fraction(539, 1000), f"Expected F > 0.539, got {float(f_exact)}"
    assert f_bill == 539146282, f"Unexpected billionths total: {f_bill}"

    avg_rank_upper = Fraction(21, 20) - Fraction(3, 10) * f_exact
    bsd_lower = Fraction(19, 24) + f_exact / 12
    rank0_lower = Fraction(3, 8) * f_exact
    rank1_lower = Fraction(19, 40) * f_exact

    # Round the printed upper bound up and every lower bound down.
    def outward(x, upper=False):
        scale = 10**9
        number = math.ceil(x*scale) if upper else math.floor(x*scale)
        assert (Fraction(number, scale) >= x if upper else Fraction(number, scale) <= x)
        return f"{number // scale}.{number % scale:09d}"

    print(f"Average rank <= {outward(avg_rank_upper, upper=True)} (< 0.89)")
    print(f"Full BSD proportion >= {outward(bsd_lower)} (> 5/6)")
    print(f"Rank 0 proportion >= {outward(rank0_lower)} (> 0.20)")
    print(f"Rank 1 proportion >= {outward(rank1_lower)} (> 0.25)")
    assert avg_rank_upper < Fraction(89, 100)
    assert bsd_lower > Fraction(5, 6)
    assert rank0_lower > Fraction(1, 5)
    assert rank1_lower > Fraction(1, 4)


def verify_local_masses_and_beta_ratio():
    print("\n=== 2. Exact Local Euler Masses I_p(1) & Archimedean Beta Ratio ===")
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        val = balance.local(p, Fraction(1, 1))
        expected = 1 - Fraction(1, p**10)
        assert val == expected, f"I_{p}(1) mismatch: {val} != {expected}"
    print("Exact identity I_p(1) = 1 - p^-10 verified for p in {2, 3, 5, 7, 11, 13, 17, 19}.")

    # Floating-point check of B(1/2, 1/3)/B(1/2, 1/6) + B(1/3, 1/6)/B(1/2, 1/6) = sqrt(3)
    def beta(x, y):
        return math.gamma(x) * math.gamma(y) / math.gamma(x + y)

    b_pos = beta(1 / 2, 1 / 6)
    b_neg = beta(1 / 2, 1 / 3) + beta(1 / 3, 1 / 6)
    ratio = b_neg / b_pos
    print(f"[float check] vol(Omega_-)/vol(Omega_+) = {ratio:.15f}, sqrt(3) = {math.sqrt(3):.15f}")
    assert abs(ratio - math.sqrt(3)) < 1e-14


def verify_selmer_first_moment_bounds():
    print("\n=== 3. Exact 5-Selmer First-Moment Inequalities (Corollary 3.2) ===")
    for r in range(15):
        assert 20 * r - 15 <= 5**r
    for s in range(15):
        sel_size = 5**s
        assert sel_size >= 1 + (24 if sel_size >= 25 else 0)
    p_corank_le_1 = 1 - Fraction(6 - 1, 24)
    avg_rank_5 = Fraction(6 + 15, 20)
    assert p_corank_le_1 == Fraction(19, 24)
    assert avg_rank_5 == Fraction(21, 20)
    print(f"5-Selmer corank <= 1 proportion >= {p_corank_le_1} ({float(p_corank_le_1):.6f})")
    print(f"5-Selmer average rank bound     <= {avg_rank_5} ({float(avg_rank_5):.6f})")


def verify_g2_local_orbit_table():
    print("\n=== 4. Exact 7-Column Local G_2(Q_p)-Orbit Table (Lemma 4.9) ===")
    # Each entry: (label, [(e_j, f_j), ...], expected |E[2](Q_p)|)
    # Orbit upper bound formula from Lemma 4.9:
    #   r = number of factors
    #   2^(r-1) classes of u modulo squares with norm a square
    #   divide by 2 if some f_j is odd (scalar nonsquare s)
    #   multiply by 2 if every e_j * f_j is even (sign of eps cannot be flipped by -1 in odd-deg factor)
    #   |E[2](Q_p)| = 1 + (number of roots of the cubic resolvent in Q_p) = 2^(k), where k =
    #     2 for 1111, 22; 1 for 112, 4, (1^2)11, (1^2)2; 0 for 13.
    cases = [
        ("1111",    [(1, 1), (1, 1), (1, 1), (1, 1)], 4),
        ("112",     [(1, 1), (1, 1), (1, 2)],         2),
        ("13",      [(1, 1), (1, 3)],                 1),
        ("4",       [(1, 4)],                         2),
        ("22",      [(1, 2), (1, 2)],                 4),
        ("(1^2)11", [(2, 1), (1, 1), (1, 1)],         2),
        ("(1^2)2",  [(2, 1), (1, 2)],                 2),
    ]
    for label, factors, expected_e2 in cases:
        assert sum(e * f for e, f in factors) == 4
        r = len(factors)
        bound = Fraction(2 ** (r - 1), 1)
        if any(f % 2 == 1 for _, f in factors):
            bound /= 2
        if all((e * f) % 2 == 0 for e, f in factors):
            bound *= 2
        assert bound == expected_e2, f"Column {label}: bound {bound} != {expected_e2}"
    print("All 7 columns of Lemma 4.9 (1111, 112, 13, 4, 22, (1^2)11, (1^2)2) verified exactly.")


def verify_c3_grassmannian_identity():
    print("\n=== 5. Exact C_3 Grassmannian Tuple-Count / Codimension Identity (Lemma 6.27) ===")
    # Directly compute E_count and E_cost from the combinatorial definitions in Lemma 6.27:
    #   r = h + 2*w
    #   E_count = b^2 + 2*v*(w - v) + (a - 2*v)*(2*w - a) + (b - a)*(h - b + a) + (2*w - a)*(b - a)
    #   E_cost  = (b - a)*r - (b - a)*(b - a + 1)/2 + (h - b + a)*a + 2*w*(a - v) - (a - v)^2
    #   D_0-saving = v*(v - 1) + 2*v*(a - 2*v) + (a - 2*v)*(a - 2*v - 1)/2
    count_checked = 0
    for w in range(1, 6):
        for h in range(0, 6):
            r = h + 2 * w
            for b in range(0, min(6, r + 1)):
                for a in range(0, b + 1):
                    if b - a > h or a > 2 * w:
                        continue
                    for v in range(0, a // 2 + 1):
                        if a - v > w:
                            continue
                        e_count = (
                            b * b
                            + 2 * v * (w - v)
                            + (a - 2 * v) * (2 * w - a)
                            + (b - a) * (h - b + a)
                            + (2 * w - a) * (b - a)
                        )
                        e_cost = (
                            (b - a) * r
                            - Fraction((b - a) * (b - a + 1), 2)
                            + (h - b + a) * a
                            + 2 * w * (a - v)
                            - (a - v) ** 2
                        )
                        expected_diff = (
                            Fraction(b * (b + 1), 2)
                            + a * b
                            - Fraction(a * (a + 1), 2)
                            - a * h
                            - v * v
                        )
                        assert e_count - e_cost == expected_diff
                        d0_saving = (
                            v * (v - 1)
                            + 2 * v * (a - 2 * v)
                            + Fraction((a - 2 * v) * (a - 2 * v - 1), 2)
                        )
                        assert d0_saving == Fraction(a * (a - 1), 2) - v * v
                        after_d0 = expected_diff - d0_saving
                        assert after_d0 == Fraction(b * (b + 1), 2) + a * (b - a - h)
                        assert after_d0 <= Fraction(b * (b + 1), 2)
                        count_checked += 1
    print(f"Verified exact w-cancellation, eq. (E_count - E_cost), and D_0-saving across {count_checked} valid tuples.")


def verify_prime_twists_and_alternating_matrices():
    print("\n=== 6. Prime-Twist Polynomial Bounds & Alternating-Matrix Proofs (Section 7) ===")
    # (a) Exact polynomial lower bounds for B_u in Theorems 7.1-7.2 (G in {S_3, C_3}):
    #   t = 2^-r, z >= t^2; B_u = (1 + 2^(1-u))/3 (u even), (5 + 2^(1-u))/6 (u odd)
    def B(u):
        return Fraction(1 + Fraction(2, 2**u), 3) if u % 2 == 0 else Fraction(5 + Fraction(2, 2**u), 6)

    for r in range(0, 12):
        t = Fraction(1, 2**r)
        if r % 2 == 1:
            # sgn(g) = -1, r odd: (1 - t) B_{r-1} = (1 + 3t - 4t^2)/3 >= 1/3
            val_neg = (1 - t) * B(r - 1)
            assert val_neg == Fraction(1 + 3 * t - 4 * t**2, 3) and val_neg >= Fraction(1, 3)
            # sgn(g) = +1, r odd (r=1 checked directly, r>=3 uses z >= t^2):
            if r == 1:
                # At r=1, t=1/2, z=1/4: m=0 gives (2/3)B(1) and (m=2, j_p=1) gives (t-z)B(0) = (1/4)B(0)
                val_pos = Fraction(2, 3) * B(1) + (t - t * t) * B(0)
                assert val_pos == Fraction(11, 12) >= Fraction(5, 6)
            else:
                z = t * t
                val_pos = Fraction(1, 3) * (2 * B(r) + (1 - 3 * t + 2 * z) * B(r - 2) + 3 * (t - z) * B(r - 1))
                assert val_pos == Fraction(15 + 3 * t + 4 * t**2 - 8 * t**3, 18) and val_pos >= Fraction(5, 6)
        else:
            # sgn(g) = -1, r even (r >= 2): (1 - t) B_{r-1} + t B_r = (5 + t)/6 >= 5/6
            if r >= 2:
                val_neg = (1 - t) * B(r - 1) + t * B(r)
                assert val_neg == Fraction(5 + t, 6) and val_neg >= Fraction(5, 6)
            # sgn(g) = +1, r even (r=0 directly 2/3 >= 1/3; r>=2 uses z >= t^2):
            if r == 0:
                assert Fraction(2, 3) * B(0) == Fraction(2, 3) >= Fraction(1, 3)
            else:
                z = t * t
                val_pos = Fraction(1, 3) * (2 * B(r) + (1 - 3 * t + 2 * z) * B(r - 2))
                assert val_pos == Fraction(3 + 9 * t - 22 * t**2 + 16 * t**3, 9) and val_pos >= Fraction(1, 3)
    print("Exact rational polynomial bounds for B_u (>= 1/3 and >= 5/6, hence 1/6 and 5/12) verified for r = 0..11.")

    # (b) Numerical check of Euler's identity for c_infty:
    c_prod1 = 1.0
    c_prod2 = 1.0
    for j in range(1, 100):
        c_prod1 /= (1.0 + 2.0 ** (-j))
        c_prod2 *= (1.0 - 2.0 ** (1 - 2 * j))
    assert abs(c_prod1 - c_prod2) < 1e-15
    print(f"[float check] c_infty = {c_prod1:.12f}, c_infty/2 = {c_prod1/2:.12f} (Euler product agrees to < 1e-15).")

    # (c) Exact Lemma 7.11 identities & Cauchy-Schwarz bound P(c=0) >= 1/81:
    for c in range(0, 10):
        m = 2**c
        t2 = (m - 1) * (m - 2) if c >= 1 else 0
        t3 = (m - 1) * (m - 2) * (m - 4) if c >= 2 else 0
        pos = max(m - 2, 0)
        assert t2 == (m - 1) * pos
        assert t3 + 3 * t2 == (m - 1) ** 2 * pos

    # Check both cases of E[T_2(c)] >= 1/3 for a >= 3:
    for a in range(3, 15):
        assert Fraction(1, 2) * (1 - Fraction(2, 2**a)) >= Fraction(3, 8) > Fraction(1, 3)
        assert (1 - Fraction(1, 2**a)) * (1 - Fraction(4, 2**a)) >= Fraction(7, 16) > Fraction(1, 3)
    # Evaluate f(x) = x^2/(8 + 3x) at x = 1/3 and check the proportion chain.
    assert Fraction(Fraction(1, 3) ** 2, 8 + 3 * Fraction(1, 3)) == Fraction(1, 81)
    assert Fraction(1, 81) / 3 == Fraction(1, 243) > Fraction(1, 300)
    assert Fraction(1, 300) / 2 > Fraction(1, 700)
    assert Fraction(1, 700) / 2 > Fraction(1, 1500)
    print("Lemma 7.11 T_2/T_3 identities, E[T_2] >= 1/3 bounds, P(c=0) >= 1/81, and 1/243 > 1/300 -> 1/700 -> 1/1500 verified.")


if __name__ == "__main__":
    verify_dyadic_j0_and_matching()
    verify_local_masses_and_beta_ratio()
    verify_selmer_first_moment_bounds()
    verify_g2_local_orbit_table()
    verify_c3_grassmannian_identity()
    verify_prime_twists_and_alternating_matrices()
    print("\nALL VERIFICATIONS PASSED.")
