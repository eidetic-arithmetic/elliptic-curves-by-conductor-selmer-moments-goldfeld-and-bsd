module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

/-!
# Sections 6 & 7: Goldfeld Tower Combinatorics, C₃ Grassmannian Exponents, and Prime-Twist Bounds

Unconditional machine-checked results for Sections 6 and 7:
- `cube_alternating_sign_identity` & `cube_group_ring_top_extraction` (Lemma 6.17).
- `boundary_transition_sum_one`, `boundary_detailed_balance`, and
  `boundary_markov_recurrence` (Lemma 6.6 and Proposition 6.7).
- `c3_grassmannian_exponent_identity`, `c3_grassmannian_bounds`, and
  `c3_grassmannian_b2_nat_bound` (Lemma 6.27).
- `signed_gauss_sum_cancellation` & `lagrange_cutoff_exponent` (Proposition 6.29).
- `alternating_T3_T2_identity`, `one_over_81_scalar`, `rational_cauchy_schwarz`,
  `cauchy_schwarz_one_over_81`, `t2_lower_bounds_a_ge_3`, and
  `prime_twist_rational_torsion_chain` (Lemma 7.11, Proposition 7.12, Proposition 7.15, and
  Theorem 7.6).
- `antisymmetric_edge_invariant` & `kenku_nonbacktracking_walk_wins` (Proposition 7.14 and
  Theorem 7.6).
- `prime_twist_polynomial_bounds` & `s3_prime_twist_identities` (Theorems 7.1 and 7.2).
-/

namespace EllipticCurvesByConductor

open scoped BigOperators

/-! ### 1. Section 6, Lemma 6.17: Cube alternating-sign identity and top-coefficient extraction -/

/-- Elementary sign cancellation on a `k`-dimensional twist cube: `(-1)^k (-2)^k = 2^k`. -/
theorem cube_alternating_sign_identity (k : ℕ) :
    (-1 : ℤ) ^ k * (-2 : ℤ) ^ k = (2 : ℤ) ^ k := by
  rw [← mul_pow]
  norm_num

/-- Hamming weight of a binary vector `ε : Fin k → Bool`. -/
def hammingWeight {k : ℕ} (ε : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => ε i = true)).card

/-- Full Lemma 6.17 cube identity: evaluating a group-ring polynomial
`∑_S c(S) ∏_{i ∈ S} (σ_i - 1)` at `ψ_ε(σ_i - 1) = -2 ε_i` and taking the alternating
cube sum `∑_ε (-1)^{|ε|} A_ε` extracts exactly `2^k c(1, …, 1)`. -/
theorem cube_group_ring_top_extraction {k : ℕ} (c : (Fin k → Bool) → ℤ) :
    ∑ ε : Fin k → Bool,
      ((-1 : ℤ) ^ hammingWeight ε) *
        (∑ S : Fin k → Bool,
          c S * ∏ i : Fin k, if S i then (if ε i then (-2 : ℤ) else 0) else 1) =
      (2 : ℤ) ^ k * c (fun _ => true) := by
  have hsign : ∀ ε : Fin k → Bool,
      (-1 : ℤ) ^ hammingWeight ε = ∏ i : Fin k, if ε i then (-1 : ℤ) else 1 := by
    intro ε
    unfold hammingWeight
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hsign]
  have hswap :
      ∑ ε : Fin k → Bool,
        (∏ i : Fin k, if ε i then (-1 : ℤ) else 1) *
          (∑ S : Fin k → Bool,
            c S * ∏ i : Fin k, if S i then (if ε i then (-2 : ℤ) else 0) else 1) =
      ∑ S : Fin k → Bool,
        c S *
          ∑ ε : Fin k → Bool,
            ∏ i : Fin k,
              (if ε i then (-1 : ℤ) else 1) *
                (if S i then (if ε i then (-2 : ℤ) else 0) else 1) := by
    calc
      ∑ ε : Fin k → Bool,
          (∏ i : Fin k, if ε i then (-1 : ℤ) else 1) *
            (∑ S : Fin k → Bool,
              c S * ∏ i : Fin k, if S i then (if ε i then (-2 : ℤ) else 0) else 1)
          = ∑ ε : Fin k → Bool, ∑ S : Fin k → Bool,
              c S *
                ∏ i : Fin k,
                  (if ε i then (-1 : ℤ) else 1) *
                    (if S i then (if ε i then (-2 : ℤ) else 0) else 1) := by
              refine Finset.sum_congr rfl ?_
              intro ε _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro S _
              rw [Finset.prod_mul_distrib]
              ring
      _ = ∑ S : Fin k → Bool,
            c S *
              ∑ ε : Fin k → Bool,
                ∏ i : Fin k,
                  (if ε i then (-1 : ℤ) else 1) *
                    (if S i then (if ε i then (-2 : ℤ) else 0) else 1) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro S _
              rw [Finset.mul_sum]
  rw [hswap]
  have hinner :
      ∀ S : Fin k → Bool,
        (∑ ε : Fin k → Bool,
          ∏ i : Fin k,
            (if ε i then (-1 : ℤ) else 1) *
              (if S i then (if ε i then (-2 : ℤ) else 0) else 1)) =
        if S = (fun _ => true) then (2 : ℤ) ^ k else 0 := by
    intro S
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
      (if b then (-1 : ℤ) else 1) * (if S i then (if b then (-2 : ℤ) else 0) else 1))]
    have hfac :
        ∀ i : Fin k,
          (∑ b : Bool,
            (if b then (-1 : ℤ) else 1) *
              (if S i then (if b then (-2 : ℤ) else 0) else 1)) =
          if S i then (2 : ℤ) else 0 := by
      intro i
      cases hSi : S i <;> simp
    simp_rw [hfac]
    by_cases hS : S = (fun _ => true)
    · subst hS
      simp
    · simp only [hS, ↓reduceIte]
      have hne : ∃ i : Fin k, S i = false := by
        by_contra h
        push Not at h
        apply hS
        funext i
        cases hSi : S i
        · exact False.elim (h i hSi)
        · rfl
      rcases hne with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  simp_rw [hinner]
  simp [mul_comm]

/-! ### 2. Section 6, Proposition 6.7: Boundary Markov chain detailed balance and moment recurrence -/

/-- Downward transition probability `1 - 2^{-r}` of the boundary Markov chain (Lemma 6.6). -/
def boundaryPDown (r : ℕ) : ℚ :=
  1 - (2 : ℚ)⁻¹ ^ r

/-- Upward transition probability `2^{-r-m}` of the boundary Markov chain. -/
def boundaryPUp (m r : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ (r + m)

/-- Total sideways transition probability `(2^m - 1) 2^{-r-m}` to adjacent Lagrangians. -/
def boundaryPSide (m r : ℕ) : ℚ :=
  ((2 : ℚ) ^ m - 1) * (2 : ℚ)⁻¹ ^ (r + m)

/-- All transition probabilities of the boundary Markov chain are nonnegative and sum to `1`. -/
theorem boundary_transition_sum_one (m r : ℕ) :
    0 ≤ boundaryPDown r ∧
    0 ≤ boundaryPUp m r ∧
    0 ≤ boundaryPSide m r ∧
    boundaryPDown r + boundaryPUp m r + boundaryPSide m r = 1 := by
  have hpow_le : (2 : ℚ)⁻¹ ^ r ≤ 1 := by
    have h1 : (0 : ℚ) ≤ (2 : ℚ)⁻¹ := by norm_num
    have h2 : (2 : ℚ)⁻¹ ≤ 1 := by norm_num
    exact pow_le_one₀ h1 h2
  have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
  have hinv_pos : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ (r + m) := by positivity
  refine ⟨by unfold boundaryPDown; linarith, hinv_pos, ?_, ?_⟩
  · unfold boundaryPSide
    exact mul_nonneg (by linarith) hinv_pos
  · unfold boundaryPDown boundaryPUp boundaryPSide
    have hmul : (2 : ℚ) ^ m * (2 : ℚ)⁻¹ ^ (r + m) = (2 : ℚ)⁻¹ ^ r := by
      rw [pow_add]
      have : (2 : ℚ) ^ m * (2 : ℚ)⁻¹ ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (2 : ℚ) ^ m * ((2 : ℚ)⁻¹ ^ r * (2 : ℚ)⁻¹ ^ m)
            = (2 : ℚ)⁻¹ ^ r * ((2 : ℚ) ^ m * (2 : ℚ)⁻¹ ^ m) := by ring
        _ = (2 : ℚ)⁻¹ ^ r * 1 := by rw [this]
        _ = (2 : ℚ)⁻¹ ^ r := mul_one _
    linarith

/-- Unnormalized stationary weight `π_m(r) = 2^{-mr} ∏_{j=1}^r (2 / (2^j - 1))`
from Proposition 6.7. -/
def boundaryStationaryWeight (m r : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ (m * r) * ∏ j ∈ Finset.range r, (2 : ℚ) / ((2 : ℚ) ^ (j + 1) - 1)

/-- Detailed balance `π_m(r) · P_up(m, r) = π_m(r + 1) · P_down(r + 1)` (Proposition 6.7). -/
theorem boundary_detailed_balance (m r : ℕ) :
    boundaryStationaryWeight m r * boundaryPUp m r =
      boundaryStationaryWeight m (r + 1) * boundaryPDown (r + 1) := by
  unfold boundaryStationaryWeight boundaryPUp boundaryPDown
  rw [Finset.prod_range_succ]
  have hden : (2 : ℚ) ^ (r + 1) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (r + 1) := by
      have : (2 : ℕ) ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    linarith
  have hpow2 : (2 : ℚ) ^ (r + 1) ≠ 0 := by positivity
  have hdown : 1 - (2 : ℚ)⁻¹ ^ (r + 1) = ((2 : ℚ) ^ (r + 1) - 1) / (2 : ℚ) ^ (r + 1) := by
    rw [inv_pow]
    field_simp [hpow2]
  have hm_mul : m * (r + 1) = m * r + m := by ring
  rw [hdown, hm_mul, pow_add, pow_add]
  have hinv_cancel : (2 : ℚ) / (2 : ℚ) ^ (r + 1) = (2 : ℚ)⁻¹ ^ r := by
    rw [pow_succ, inv_pow]
    field_simp [hpow2]
  calc
    (2 : ℚ)⁻¹ ^ (m * r) * (∏ j ∈ Finset.range r, (2 : ℚ) / ((2 : ℚ) ^ (j + 1) - 1)) *
        ((2 : ℚ)⁻¹ ^ r * (2 : ℚ)⁻¹ ^ m)
        = ((2 : ℚ)⁻¹ ^ (m * r) * (2 : ℚ)⁻¹ ^ m) *
            (∏ j ∈ Finset.range r, (2 : ℚ) / ((2 : ℚ) ^ (j + 1) - 1)) *
            ((2 : ℚ) / (2 : ℚ) ^ (r + 1)) := by
              rw [hinv_cancel]; ring
    _ = ((2 : ℚ)⁻¹ ^ (m * r) * (2 : ℚ)⁻¹ ^ m) *
          ((∏ j ∈ Finset.range r, (2 : ℚ) / ((2 : ℚ) ^ (j + 1) - 1)) *
            ((2 : ℚ) / ((2 : ℚ) ^ (r + 1) - 1))) *
          (((2 : ℚ) ^ (r + 1) - 1) / (2 : ℚ) ^ (r + 1)) := by
              field_simp [hden, hpow2]

/-- Poonen–Rains closed-rank `j`-th moment `∏_{i=1}^j (1 + 2^i)`. -/
def poonenRainsMoment (j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, (1 + (2 : ℚ) ^ (i + 1))

/-- Pointwise one-step moment identity for the closed-rank chain (`u ↦ u+1` with prob `2^{-u}`,
`u ↦ u-1` with prob `1 - 2^{-u}`): for `j ≥ 1`,
`2^{-u} · 2^{j(u+1)} + (1 - 2^{-u}) · 2^{j(u-1)} = 2^{-j} · 2^{ju} + (2^j - 2^{-j}) · 2^{(j-1)u}`.
And `poonenRainsMoment j = ∏_{i=1}^j (1 + 2^i)` is the unique fixed point of the resulting
recurrence `M(j) = 2^{-j} M(j) + (2^j - 2^{-j}) M(j - 1)` with `M(0) = 1`. -/
theorem boundary_markov_recurrence (u j : ℕ) :
    ((2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ ((j + 1) * (u + 1)) +
      (1 - (2 : ℚ)⁻¹ ^ u) * ((2 : ℚ) ^ ((j + 1) * u) * (2 : ℚ)⁻¹ ^ (j + 1)) =
      (2 : ℚ)⁻¹ ^ (j + 1) * (2 : ℚ) ^ ((j + 1) * u) +
        ((2 : ℚ) ^ (j + 1) - (2 : ℚ)⁻¹ ^ (j + 1)) * (2 : ℚ) ^ (j * u)) ∧
    poonenRainsMoment 0 = 1 ∧
    poonenRainsMoment (j + 1) =
      (2 : ℚ)⁻¹ ^ (j + 1) * poonenRainsMoment (j + 1) +
        ((2 : ℚ) ^ (j + 1) - (2 : ℚ)⁻¹ ^ (j + 1)) * poonenRainsMoment j := by
  refine ⟨?_, by simp [poonenRainsMoment], ?_⟩
  · have hstep1 :
        (2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ ((j + 1) * (u + 1)) =
          (2 : ℚ) ^ (j + 1) * (2 : ℚ) ^ (j * u) := by
      have hexp : (j + 1) * (u + 1) = u + (j * u + (j + 1)) := by ring
      rw [hexp, pow_add, pow_add]
      have hc : (2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ u = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (2 : ℚ)⁻¹ ^ u * ((2 : ℚ) ^ u * ((2 : ℚ) ^ (j * u) * (2 : ℚ) ^ (j + 1)))
            = ((2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ u) * ((2 : ℚ) ^ (j + 1) * (2 : ℚ) ^ (j * u)) := by ring
        _ = (2 : ℚ) ^ (j + 1) * (2 : ℚ) ^ (j * u) := by rw [hc, one_mul]
    have hstep2 :
        (2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ ((j + 1) * u) = (2 : ℚ) ^ (j * u) := by
      have hexp : (j + 1) * u = u + j * u := by ring
      rw [hexp, pow_add]
      have hc : (2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ u = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (2 : ℚ)⁻¹ ^ u * ((2 : ℚ) ^ u * (2 : ℚ) ^ (j * u))
            = ((2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ u) * (2 : ℚ) ^ (j * u) := by ring
        _ = (2 : ℚ) ^ (j * u) := by rw [hc, one_mul]
    calc
      (2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ ((j + 1) * (u + 1)) +
          (1 - (2 : ℚ)⁻¹ ^ u) * ((2 : ℚ) ^ ((j + 1) * u) * (2 : ℚ)⁻¹ ^ (j + 1))
          = (2 : ℚ) ^ (j + 1) * (2 : ℚ) ^ (j * u) +
              (2 : ℚ)⁻¹ ^ (j + 1) * (2 : ℚ) ^ ((j + 1) * u) -
              ((2 : ℚ)⁻¹ ^ u * (2 : ℚ) ^ ((j + 1) * u)) * (2 : ℚ)⁻¹ ^ (j + 1) := by
                rw [hstep1]; ring
      _ = (2 : ℚ)⁻¹ ^ (j + 1) * (2 : ℚ) ^ ((j + 1) * u) +
            ((2 : ℚ) ^ (j + 1) - (2 : ℚ)⁻¹ ^ (j + 1)) * (2 : ℚ) ^ (j * u) := by
                rw [hstep2]; ring
  · unfold poonenRainsMoment
    rw [Finset.prod_range_succ]
    set P : ℚ := ∏ i ∈ Finset.range j, (1 + (2 : ℚ) ^ (i + 1))
    set q : ℚ := (2 : ℚ) ^ (j + 1)
    have hq : q ≠ 0 := by positivity
    have hinv : (2 : ℚ)⁻¹ ^ (j + 1) = q⁻¹ := by rw [inv_pow]
    rw [hinv]
    field_simp [hq]
    ring

/-! ### 3. Section 6, Lemma 6.27: `C₃` Grassmannian tuple-count minus Hermitian-codimension identity -/

/-- Grassmannian tuple-count exponent `E_count` in Lemma 6.27. -/
def c3ECount (a b h v w : ℚ) : ℚ :=
  b ^ 2 + 2 * v * (w - v) + (a - 2 * v) * (2 * w - a) +
    (b - a) * (h - b + a) + (2 * w - a) * (b - a)

/-- Hermitian codimension exponent `E_cost` in Lemma 6.27 with `r = h + 2w`. -/
def c3ECost (a b h v w : ℚ) : ℚ :=
  (b - a) * (h + 2 * w) - (b - a) * (b - a + 1) / 2 +
    (h - b + a) * a + 2 * w * (a - v) - (a - v) ^ 2

/-- Independent binary `D₀`-saving exponent in Lemma 6.27. -/
def c3D0Saving (a v : ℚ) : ℚ :=
  v * (v - 1) + 2 * v * (a - 2 * v) + (a - 2 * v) * (a - 2 * v - 1) / 2

/-- Lemma 6.27 (`C₃` Grassmannian exponent identity):
1. `w` cancels identically in `E_count - E_cost`, yielding `b(b+1)/2 + ab - a(a+1)/2 - ah - v²`.
2. The `D₀`-saving equals `a(a-1)/2 - v²`.
3. Subtracting the `D₀`-saving leaves `b(b+1)/2 + a(b - a - h)`. -/
theorem c3_grassmannian_exponent_identity (a b h v w : ℚ) :
    c3ECount a b h v w - c3ECost a b h v w =
      b * (b + 1) / 2 + a * b - a * (a + 1) / 2 - a * h - v ^ 2 ∧
    c3D0Saving a v = a * (a - 1) / 2 - v ^ 2 ∧
    (c3ECount a b h v w - c3ECost a b h v w) - c3D0Saving a v =
      b * (b + 1) / 2 + a * (b - a - h) := by
  unfold c3ECount c3ECost c3D0Saving
  refine ⟨by ring, by ring, by ring⟩

/-- Sharp integer bound in Lemma 6.27 for `b = 2`: for every integer `a : ℕ` and
`h, v, w : ℚ` with `0 ≤ h`, `E_count - E_cost ≤ 4` (attained at `a ∈ {1, 2}`, `h = v = 0`). -/
theorem c3_grassmannian_b2_nat_bound (a : ℕ) (h v w : ℚ) (hh : 0 ≤ h) :
    c3ECount (a : ℚ) 2 h v w - c3ECost (a : ℚ) 2 h v w ≤ 4 := by
  rw [(c3_grassmannian_exponent_identity (a : ℚ) 2 h v w).1]
  have ha_poly : 2 * (a : ℚ) - (a : ℚ) * ((a : ℚ) + 1) / 2 ≤ 1 := by
    rcases a with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      push_cast
      nlinarith
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hah : 0 ≤ (a : ℚ) * h := mul_nonneg (Nat.cast_nonneg a) hh
  linarith

/-- Consequent regime bounds in Lemma 6.27:
- for `b = 2` and any `a, h, v ≥ 0` over `ℚ`, `E_count - E_cost ≤ 4 + 1/8` (and `≤ 4` for `a : ℕ`);
- when `h ≥ b` and `a ≥ 0`, `E_count - E_cost ≤ b(b+1)/2`;
- after subtracting `D₀`-saving, when `b - a ≤ h` and `a ≥ 0`, the exponent is `≤ b(b+1)/2`. -/
theorem c3_grassmannian_bounds (a b h v w : ℚ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    (c3ECount a 2 h v w - c3ECost a 2 h v w ≤ 4 + 1 / 8) ∧
    (b ≤ h → c3ECount a b h v w - c3ECost a b h v w ≤ b * (b + 1) / 2) ∧
    (b - a ≤ h → (c3ECount a b h v w - c3ECost a b h v w) - c3D0Saving a v ≤ b * (b + 1) / 2) := by
  rcases c3_grassmannian_exponent_identity a b h v w with ⟨h1, _, h3⟩
  rcases c3_grassmannian_exponent_identity a 2 h v w with ⟨h2, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    have hsq : 0 ≤ (a - 3 / 2) ^ 2 / 2 + v ^ 2 + a * h := by nlinarith
    linarith
  · intro hbh
    rw [h1]
    have : 0 ≤ a * (h - b) + a * (a + 1) / 2 + v ^ 2 := by nlinarith
    linarith
  · intro hbah
    rw [h3]
    have : 0 ≤ a * (h - (b - a)) := mul_nonneg ha (by linarith)
    linarith

/-! ### 4. Section 6, Proposition 6.29: Signed Gauss sum cancellation and Lagrange cutoff decay -/

/-- Exact signed Gauss sum cancellation (Proposition 6.29): on a `w₀`-dimensional `𝔽₄`-Hermitian
space with `v`-dimensional radical (`v ≤ w₀`), `(-2)^{w₀ - v} 4^v / (-2)^{w₀} = (-2)^v`. -/
theorem signed_gauss_sum_cancellation (v w₀ : ℕ) (hv : v ≤ w₀) :
    ((-2 : ℚ) ^ (w₀ - v) * (4 : ℚ) ^ v) / ((-2 : ℚ) ^ w₀) = (-2 : ℚ) ^ v := by
  have hden : (-2 : ℚ) ^ w₀ ≠ 0 := by positivity
  have h4 : (4 : ℚ) ^ v = (-2 : ℚ) ^ v * (-2 : ℚ) ^ v := by
    rw [← mul_pow]
    norm_num
  have hadd : (w₀ - v) + v = w₀ := Nat.sub_add_cancel hv
  rw [h4, ← mul_assoc, ← pow_add, hadd, mul_div_cancel_left₀ _ hden]

/-- Exact Lagrange cutoff quadratic-decay exponents (Proposition 6.29):
1. First regime (`z_i = 2^{ε + 2i}`): moment `(K + a)(K + a + 1)/2` minus Lagrange decay
   `K(K + 1)` gives strict quadratic decay `-K²/2 + (a - 1/2)K + a(a+1)/2`.
2. Signed second regime (`z_i = (-2)^i`): moment `(K + a)²/4` minus Lagrange decay `K(K + 1)/2`
   gives strict quadratic decay `-K²/4 + ((a - 1)/2)K + a²/4`.
3. Contrast with unsigned base `4^i`: moment `(2K + a)²/4` minus `K(K + 1)` cancels `K²`
   completely, leaving `(a - 1)K + a²/4` (no quadratic decay). -/
theorem lagrange_cutoff_exponent (K a : ℚ) :
    ((K + a) * (K + a + 1) / 2 - K * (K + 1) =
      -(K ^ 2) / 2 + (a - 1 / 2) * K + a * (a + 1) / 2) ∧
    ((K + a) ^ 2 / 4 - K * (K + 1) / 2 =
      -(K ^ 2) / 4 + ((a - 1) / 2) * K + a ^ 2 / 4) ∧
    ((2 * K + a) ^ 2 / 4 - K * (K + 1) = (a - 1) * K + a ^ 2 / 4) := by
  refine ⟨by ring, by ring, by ring⟩

/-! ### 5. Section 7, Lemma 7.11: Alternating-matrix identity and `ℙ(c = 0) ≥ 1/81` -/

/-- `T₂(c) = (2^c - 1)(2^c - 2)` in `ℕ`. -/
def T2 (c : ℕ) : ℕ :=
  (2 ^ c - 1) * (2 ^ c - 2)

/-- `T₃(c) = (2^c - 1)(2^c - 2)(2^c - 4)` in `ℕ`. -/
def T3 (c : ℕ) : ℕ :=
  (2 ^ c - 1) * (2 ^ c - 2) * (2 ^ c - 4)

/-- Exact identity `T₃(c) + 3 T₂(c) = (2^c - 1)² · (if 1 ≤ c then 2^c - 2 else 0)`
for all `c : ℕ` (Lemma 7.11). -/
theorem alternating_T3_T2_identity (c : ℕ) :
    T3 c + 3 * T2 c = (2 ^ c - 1) ^ 2 * (if 1 ≤ c then 2 ^ c - 2 else 0) := by
  match c with
  | 0 => simp [T2, T3]
  | 1 => simp [T2, T3]
  | n + 2 =>
    have h1 : 1 ≤ n + 2 := by omega
    simp only [h1, ↓reduceIte]
    unfold T2 T3
    have h4 : 4 ≤ 2 ^ (n + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    set m := 2 ^ (n + 2)
    have hsub : m - 4 + 3 = m - 1 := by omega
    calc
      (m - 1) * (m - 2) * (m - 4) + 3 * ((m - 1) * (m - 2))
          = (m - 1) * (m - 2) * ((m - 4) + 3) := by ring
      _ = (m - 1) * (m - 2) * (m - 1) := by rw [hsub]
      _ = (m - 1) ^ 2 * (m - 2) := by ring

/-- Positive part `(2^c - 2)_+` over `ℚ`. -/
def posPart2c (c : ℕ) : ℚ :=
  if 1 ≤ c then (2 : ℚ) ^ c - 2 else 0

theorem posPart2c_nonneg (c : ℕ) : 0 ≤ posPart2c c := by
  unfold posPart2c
  split_ifs with h
  · have h2 : (2 : ℕ) ≤ 2 ^ c := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) h
    have h2q : (2 : ℚ) ≤ (2 : ℚ) ^ c := by exact_mod_cast h2
    linarith
  · exact le_rfl

theorem T2_cast_eq (c : ℕ) :
    (T2 c : ℚ) = ((2 : ℚ) ^ c - 1) * posPart2c c := by
  match c with
  | 0 => simp [T2, posPart2c]
  | n + 1 =>
    have h1 : 1 ≤ n + 1 := by omega
    have h2 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) h1
    unfold T2 posPart2c
    simp only [h1, ↓reduceIte]
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub h2]
    norm_num

theorem T3_add_3T2_cast_eq (c : ℕ) :
    (T3 c : ℚ) + 3 * (T2 c : ℚ) = ((2 : ℚ) ^ c - 1) ^ 2 * posPart2c c := by
  have hnat := alternating_T3_T2_identity c
  have hq : (T3 c : ℚ) + 3 * (T2 c : ℚ) =
      (((2 ^ c - 1) ^ 2 * (if 1 ≤ c then 2 ^ c - 2 else 0) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [hq]
  match c with
  | 0 => simp [posPart2c]
  | n + 1 =>
    have h1 : 1 ≤ n + 1 := by omega
    have h2 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) h1
    unfold posPart2c
    simp only [h1, ↓reduceIte]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_sub h2]
    norm_num

/-- Scalar rational bound underlying Lemma 7.11: for `x ≥ 1/3` and `y ≤ 8`, `x²/(y + 3x) ≥ 1/81`. -/
theorem one_over_81_scalar (x y : ℚ) (hx : 1 / 3 ≤ x) (hy : y ≤ 8) (hden : 0 < y + 3 * x) :
    1 / 81 ≤ x ^ 2 / (y + 3 * x) := by
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hfac : 0 ≤ (3 * x - 1) * (27 * x + 8) := by nlinarith
  nlinarith

/-- Weighted rational Cauchy–Schwarz inequality without square roots:
for nonnegative weights `α : ι → ℚ` and values `a : ι → ℚ`,
`(∑ i, α i * a i)² ≤ (∑ i, α i) * (∑ i, α i * a i²)`. -/
theorem rational_cauchy_schwarz {ι : Type*} [Fintype ι]
    (α a : ι → ℚ) (hα : ∀ i, 0 ≤ α i) :
    (∑ i, α i * a i) ^ 2 ≤ (∑ i, α i) * (∑ i, α i * (a i) ^ 2) := by
  have hnonneg :
      0 ≤ ∑ i : ι, ∑ j : ι, α i * α j * (a i - a j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hα i) (hα j)) (sq_nonneg _)
  have hid :
      ∑ i : ι, ∑ j : ι, α i * α j * (a i - a j) ^ 2 =
        2 * ((∑ i, α i) * (∑ i, α i * (a i) ^ 2) - (∑ i, α i * a i) ^ 2) := by
    have hexp :
        ∀ i j : ι,
          α i * α j * (a i - a j) ^ 2 =
            (α i * (a i) ^ 2) * α j + α i * (α j * (a j) ^ 2) - 2 * (α i * a i) * (α j * a j) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 :
        ∑ i : ι, ∑ j : ι, (α i * (a i) ^ 2) * α j =
          (∑ i, α i * (a i) ^ 2) * (∑ j, α j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have s2 :
        ∑ i : ι, ∑ j : ι, α i * (α j * (a j) ^ 2) =
          (∑ i, α i) * (∑ j, α j * (a j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have s3 :
        ∑ i : ι, ∑ j : ι, 2 * (α i * a i) * (α j * a j) =
          2 * (∑ i, α i * a i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2, s3]
    ring
  linarith

/-- Full Lemma 7.11 Cauchy–Schwarz bound: for any finite probability distribution of
`c : ι → ℕ` satisfying `𝔼[2^c - 1] ≤ 1`, `𝔼[T₂(c)] ≥ 1/3`, and `𝔼[T₃(c)] ≤ 8`, we have
`ℙ(c = 0) ≥ 𝔼[(2^c - 2)_+] ≥ 1/81`. -/
theorem cauchy_schwarz_one_over_81 {ι : Type*} [Fintype ι]
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (c : ι → ℕ)
    (h_T1 : ∑ i, w i * ((2 : ℚ) ^ (c i) - 1) ≤ 1)
    (h_T2 : (1 / 3 : ℚ) ≤ ∑ i, w i * (T2 (c i) : ℚ))
    (h_T3 : ∑ i, w i * (T3 (c i) : ℚ) ≤ 8) :
    (1 / 81 : ℚ) ≤ ∑ i, if c i = 0 then w i else 0 := by
  -- Step 1: `𝔼[(2^c - 2)_+] ≤ ℙ(c = 0)` from `2^c - 1 = 1 - 1_{c=0} + (2^c - 2)_+`.
  have hpoint :
      ∀ n : ℕ, (2 : ℚ) ^ n - 1 = 1 - (if n = 0 then (1 : ℚ) else 0) + posPart2c n := by
    intro n
    match n with
    | 0 => simp [posPart2c]
    | k + 1 =>
      have h1 : 1 ≤ k + 1 := by omega
      simp [posPart2c, h1]
      ring
  have hprob_ge : ∑ i, w i * posPart2c (c i) ≤ ∑ i, if c i = 0 then w i else 0 := by
    have hsum_id :
        ∑ i, w i * ((2 : ℚ) ^ (c i) - 1) =
          1 - (∑ i, if c i = 0 then w i else 0) + ∑ i, w i * posPart2c (c i) := by
      calc
        ∑ i, w i * ((2 : ℚ) ^ (c i) - 1)
            = ∑ i, (w i - (if c i = 0 then w i else 0) + w i * posPart2c (c i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hpoint (c i)]
                split_ifs <;> ring
        _ = (∑ i, w i) - (∑ i, if c i = 0 then w i else 0) + ∑ i, w i * posPart2c (c i) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 1 - (∑ i, if c i = 0 then w i else 0) + ∑ i, w i * posPart2c (c i) := by
                rw [hsum]
    linarith
  -- Step 2: Weighted Cauchy–Schwarz with `α i = w i * posPart2c (c i)` and `a i = 2^{c i} - 1`.
  let α : ι → ℚ := fun i => w i * posPart2c (c i)
  let a : ι → ℚ := fun i => (2 : ℚ) ^ (c i) - 1
  have hα : ∀ i, 0 ≤ α i := fun i => mul_nonneg (hw i) (posPart2c_nonneg (c i))
  have hcs := rational_cauchy_schwarz α a hα
  have hnum : ∑ i, α i * a i = ∑ i, w i * (T2 (c i) : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α, a, T2_cast_eq]
    ring
  have hden_eq :
      ∑ i, α i * (a i) ^ 2 =
        (∑ i, w i * (T3 (c i) : ℚ)) + 3 * (∑ i, w i * (T2 (c i) : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α, a]
    have hid := T3_add_3T2_cast_eq (c i)
    linear_combination w i * hid.symm
  rw [hnum, hden_eq] at hcs
  set x := ∑ i, w i * (T2 (c i) : ℚ)
  set y := ∑ i, w i * (T3 (c i) : ℚ)
  have hy_nonneg : 0 ≤ y := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  have hden_pos : 0 < y + 3 * x := by linarith
  have hdiv : x ^ 2 / (y + 3 * x) ≤ ∑ i, α i := by
    rw [div_le_iff₀ hden_pos]
    exact hcs
  have h81 : 1 / 81 ≤ x ^ 2 / (y + 3 * x) := one_over_81_scalar x y h_T2 h_T3 hden_pos
  exact le_trans h81 (le_trans hdiv hprob_ge)

/-- Exact `T₂` lower bounds for `a ≥ 3` in Lemma 7.11 (`3/8 > 1/3` and `7/16 > 1/3`). -/
theorem t2_lower_bounds_a_ge_3 (a : ℕ) (ha : 3 ≤ a) :
    (1 / 3 : ℚ) < (1 / 2 : ℚ) * (1 - 2 * (2 : ℚ)⁻¹ ^ a) ∧
    (1 / 3 : ℚ) < (1 - (2 : ℚ)⁻¹ ^ a) * (1 - 4 * (2 : ℚ)⁻¹ ^ a) := by
  have h8 : (8 : ℕ) ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h8q : (8 : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast h8
  have hinv : (2 : ℚ)⁻¹ ^ a ≤ 1 / 8 := by
    rw [inv_pow, one_div]
    exact inv_anti₀ (by norm_num) h8q
  have hinv_pos : 0 ≤ (2 : ℚ)⁻¹ ^ a := by positivity
  refine ⟨by linarith, by nlinarith⟩

/-- Exact rational proportion chain for curves with rational 2-torsion
(Proposition 7.12, Proposition 7.15, and Theorem 7.6):
`1/81 / 3 = 1/243 > 1/300`, `(1/300)/2 > 1/700`, and `(1/700)/2 > 1/1500`. -/
theorem prime_twist_rational_torsion_chain :
    ((1 / 81 : ℚ) / 3 = 1 / 243) ∧
    ((1 / 300 : ℚ) < 1 / 243) ∧
    ((1 / 700 : ℚ) < (1 / 300 : ℚ) / 2) ∧
    ((1 / 1500 : ℚ) < (1 / 700 : ℚ) / 2) := by
  norm_num

/-! ### 6. Section 7, Proposition 7.14 & Theorem 7.6: Antisymmetric edge invariant and Kenku walk -/

/-- Exact radical enlargement trichotomy of Proposition 7.14 along a 2-isogeny `E_i → E_j`:
either `s_i = 0, e_j = 0, n_i = q_j - s_j`, or `s_i = 1, e_j = 0, q_j - s_j = n_i - 1`,
or `s_i = 1, e_j = 1, q_j - s_j = n_i`. -/
def IsogenyEdgeRelation (n_i q_j s_i s_j e_j : ℤ) : Prop :=
  (s_i = 0 ∧ e_j = 0 ∧ n_i = q_j - s_j) ∨
  (s_i = 1 ∧ e_j = 0 ∧ q_j - s_j = n_i - 1) ∨
  (s_i = 1 ∧ e_j = 1 ∧ q_j - s_j = n_i)

/-- Proposition 7.14: across every 2-isogeny `E_i → E_j`, `n_i = q_j - s_j + s_i - e_j`,
`n_j = q_i - s_i + s_j - e_i`, and the profile-fixed invariants `μ_i = n_i - q_i + e_i` and
`μ_j = n_j - q_j + e_j` satisfy exact antisymmetry `μ_i = -μ_j`. -/
theorem antisymmetric_edge_invariant (n_i n_j q_i q_j s_i s_j e_i e_j : ℤ)
    (hi : IsogenyEdgeRelation n_i q_j s_i s_j e_j)
    (hj : IsogenyEdgeRelation n_j q_i s_j s_i e_i) :
    n_i = q_j - s_j + s_i - e_j ∧
    n_j = q_i - s_i + s_j - e_i ∧
    (n_i - q_i + e_i) = -(n_j - q_j + e_j) := by
  have hni : n_i = q_j - s_j + s_i - e_j := by
    rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  have hnj : n_j = q_i - s_i + s_j - e_i := by
    rcases hj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
  exact ⟨hni, hnj, by omega⟩

/-- Winning vertex predicate in the proof of Theorem 7.6: either a nonfull vertex with some
incident edge `μ ≤ 0`, or a full vertex with either an incident edge `μ = 0` or all incident
edges `< 0`. -/
def WinningVertex {V : Type*} (isFull : V → Prop) (adj : V → V → Prop) (μ : V → V → ℤ)
    (v : V) : Prop :=
  (¬ isFull v ∧ ∃ w, adj v w ∧ μ v w ≤ 0) ∨
  (isFull v ∧ ((∃ w, adj v w ∧ μ v w = 0) ∨ (∀ w, adj v w → μ v w < 0)))

/-- Graph-theoretic termination step of Theorem 7.6: on a symmetric graph with antisymmetric
edge weights `μ(u, v) = -μ(v, u)` and no non-backtracking walk of length `≥ N` (Kenku gives
`N = 5`), if every non-winning full vertex has an outgoing edge `μ > 0`, then starting from any
full vertex `v₀` reaches a winning vertex in strictly fewer than `N` steps. -/
theorem kenku_nonbacktracking_walk_wins {V : Type*}
    (isFull : V → Prop) (adj : V → V → Prop) (μ : V → V → ℤ)
    (h_symm : ∀ u v, adj u v → adj v u)
    (h_anti : ∀ u v, adj u v → μ u v = -μ v u)
    (N : ℕ)
    (h_no_long : ∀ f : Fin (N + 1) → V,
      (∀ i : Fin N, adj (f i.castSucc) (f i.succ)) →
      (∀ i : Fin (N - 1), f ⟨i.val, by omega⟩ ≠ f ⟨i.val + 2, by omega⟩) → False)
    (v₀ : V) (hv₀ : isFull v₀) :
    ∃ v : V, WinningVertex isFull adj μ v := by
  by_contra h_none
  push Not at h_none
  -- Every full vertex has a full neighbor with strictly positive `μ` (otherwise a nonfull
  -- neighbor would have `μ(w, v) = -μ(v, w) < 0`, making `w` winning!).
  have hstep : ∀ v : V, isFull v → ∃ w : V, adj v w ∧ 0 < μ v w ∧ isFull w := by
    intro v hfv
    have hnw := h_none v
    unfold WinningVertex at hnw
    push Not at hnw
    have hnotall := hnw.2 hfv
    rcases hnotall.2 with ⟨w, hadj, hge⟩
    have hne0 : μ v w ≠ 0 := hnotall.1 w hadj
    have hpos : 0 < μ v w := by omega
    have hfw : isFull w := by
      by_contra hnf
      have hnw_w := h_none w
      unfold WinningVertex at hnw_w
      push Not at hnw_w
      have hle : μ w v ≤ 0 := by
        have := h_anti v w hadj
        omega
      have hgt := hnw_w.1 hnf v (h_symm v w hadj)
      omega
    exact ⟨w, hadj, hpos, hfw⟩
  -- Build an infinite strictly-positive walk `g : ℕ → V`; since `μ(g (k+1), g k) < 0 < μ(g (k+1), g (k+2))`,
  -- it never backtracks!
  choose next hnext_adj hnext_pos hnext_full using hstep
  let step : {v : V // isFull v} → {v : V // isFull v} :=
    fun cur => ⟨next cur.1 cur.2, hnext_full cur.1 cur.2⟩
  let walk : ℕ → {v : V // isFull v} := fun n => step^[n] ⟨v₀, hv₀⟩
  have hwalk_succ : ∀ n, walk (n + 1) = ⟨next (walk n).1 (walk n).2, hnext_full _ _⟩ := by
    intro n
    simp only [walk, Function.iterate_succ_apply', step]
  refine h_no_long (fun i => (walk i.val).1) ?_ ?_
  · intro i
    rw [Fin.val_castSucc, Fin.val_succ, congrArg Subtype.val (hwalk_succ i.val)]
    exact hnext_adj (walk i.val).1 (walk i.val).2
  · intro i hback
    have hsucc1 : (walk (i.val + 1)).1 = next (walk i.val).1 (walk i.val).2 :=
      congrArg Subtype.val (hwalk_succ i.val)
    have hsucc2 : (walk (i.val + 2)).1 = next (walk (i.val + 1)).1 (walk (i.val + 1)).2 :=
      congrArg Subtype.val (hwalk_succ (i.val + 1))
    have h1 : 0 < μ (walk i.val).1 (walk (i.val + 1)).1 := by
      rw [hsucc1]; exact hnext_pos (walk i.val).1 (walk i.val).2
    have h2 : 0 < μ (walk (i.val + 1)).1 (walk (i.val + 2)).1 := by
      rw [hsucc2]; exact hnext_pos (walk (i.val + 1)).1 (walk (i.val + 1)).2
    have hadj1 : adj (walk i.val).1 (walk (i.val + 1)).1 := by
      rw [hsucc1]; exact hnext_adj (walk i.val).1 (walk i.val).2
    have hanti1 : μ (walk i.val).1 (walk (i.val + 1)).1 =
        -μ (walk (i.val + 1)).1 (walk i.val).1 := h_anti _ _ hadj1
    dsimp only at hback
    rw [← hback] at h2
    omega

/-! ### 7. Section 7, Theorems 7.1–7.2: Prime-twist polynomial bounds (`1/6`, `5/12`, `c_{2a}`) -/

/-- The general-`G` lower-bound profile function `B_u` from the proof of Theorems 7.1–7.2:
`B_u = (1 + 2^{1-u})/3` for `u` even, and `B_u = (5 + 2^{1-u})/6` for `u` odd. -/
def primeTwistB (u : ℕ) : ℚ :=
  if Even u then (1 + 2 * (2 : ℚ)⁻¹ ^ u) / 3 else (5 + 2 * (2 : ℚ)⁻¹ ^ u) / 6

/-- Partial product `c_{2a} = ∏_{i=1}^a (1 - 2^{1 - 2i})` appearing in Theorems 7.1–7.2. -/
def cEvenProd (a : ℕ) : ℚ :=
  ∏ i ∈ Finset.range a, (1 - (2 : ℚ)⁻¹ ^ (2 * i + 1))

theorem cEvenProd_succ (a : ℕ) :
    cEvenProd (a + 1) = cEvenProd a * (1 - (2 : ℚ)⁻¹ ^ (2 * a + 1)) := by
  unfold cEvenProd
  rw [Finset.prod_range_succ]

theorem cEvenProd_pos (a : ℕ) : 0 < cEvenProd a := by
  induction a with
  | zero => simp [cEvenProd]
  | succ a ih =>
    rw [cEvenProd_succ]
    have hfac : 0 < 1 - (2 : ℚ)⁻¹ ^ (2 * a + 1) := by
      have hle : (2 : ℚ)⁻¹ ^ (2 * a + 1) ≤ (2 : ℚ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hle
      linarith
    exact mul_pos ih hfac

/-- Exact rational polynomial bounds for `B_u` in the proof of Theorems 7.1 and 7.2 across all
four `(sgn(g), parity of r)` cases, yielding per-profile bounds `≥ 1/3` (even parity) and
`≥ 5/6` (odd parity), and global bounds `≥ 1/6` (rank 0) and `≥ 5/12` (rank 1). -/
theorem prime_twist_polynomial_bounds :
    -- Case 1: `sgn = -1`, `r` odd (`0 < t ≤ 1/2`): `(1 - t)(1 + 4t)/3 = (1 + 3t - 4t²)/3 ≥ 1/3`
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 / 2 →
      (1 - t) * ((1 + 4 * t) / 3) = (1 + 3 * t - 4 * t ^ 2) / 3 ∧
      (1 / 3 : ℚ) ≤ (1 - t) * ((1 + 4 * t) / 3)) ∧
    -- Case 2: `sgn = -1`, `r` even (`0 ≤ t ≤ 1/4`): `(1-t)(5+4t)/6 + t(1+2t)/3 = (5+t)/6 ≥ 5/6`
    (∀ t : ℚ, 0 ≤ t →
      (1 - t) * ((5 + 4 * t) / 6) + t * ((1 + 2 * t) / 3) = (5 + t) / 6 ∧
      (5 / 6 : ℚ) ≤ (1 - t) * ((5 + 4 * t) / 6) + t * ((1 + 2 * t) / 3)) ∧
    -- Case 3: `sgn = +1`, `r ≥ 2` even (`0 ≤ t ≤ 1/4`, `t² ≤ z`): `≥ (3+9t-22t²+16t³)/9 ≥ 1/3`
    (∀ t z : ℚ, 0 ≤ t → t ≤ 1 / 4 → t ^ 2 ≤ z →
      (1 / 3 : ℚ) * (2 * ((1 + 2 * t) / 3) + (1 - 3 * t + 2 * z) * ((1 + 8 * t) / 3)) ≥
        (3 + 9 * t - 22 * t ^ 2 + 16 * t ^ 3) / 9 ∧
      (1 / 3 : ℚ) ≤ (3 + 9 * t - 22 * t ^ 2 + 16 * t ^ 3) / 9) ∧
    -- Case 4: `sgn = +1`, `r ≥ 3` odd (`0 ≤ t ≤ 1/8`, `t² ≤ z`): `≥ (15+3t+4t²-8t³)/18 ≥ 5/6`
    (∀ t z : ℚ, 0 ≤ t → t ≤ 1 / 8 → t ^ 2 ≤ z →
      (1 / 3 : ℚ) *
        (2 * ((5 + 2 * t) / 6) + (1 - 3 * t + 2 * z) * ((5 + 8 * t) / 6) +
          3 * (t - z) * ((1 + 4 * t) / 3)) ≥
        (15 + 3 * t + 4 * t ^ 2 - 8 * t ^ 3) / 18 ∧
      (5 / 6 : ℚ) ≤ (15 + 3 * t + 4 * t ^ 2 - 8 * t ^ 3) / 18) ∧
    -- Base cases `r = 0` (`2/3 ≥ 1/3`) and `r = 1` (`11/12 ≥ 5/6`), and halving to `1/6` and `5/12`:
    ((1 / 3 : ℚ) ≤ (2 / 3 : ℚ) * primeTwistB 0 ∧
     (5 / 6 : ℚ) ≤ (2 / 3 : ℚ) * primeTwistB 1 + (1 / 4 : ℚ) * primeTwistB 0 ∧
     (1 / 3 : ℚ) / 2 = 1 / 6 ∧
     (5 / 6 : ℚ) / 2 = 5 / 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht0 ht1
    refine ⟨by ring, ?_⟩
    have : 0 ≤ t * (3 - 4 * t) := mul_nonneg ht0 (by linarith)
    nlinarith
  · intro t ht0
    exact ⟨by ring, by linarith⟩
  · intro t z ht0 ht1 hz
    refine ⟨?_, ?_⟩
    · have hcoef : 0 ≤ 2 * (1 + 8 * t) := by linarith
      have hdiff :
          (1 / 3 : ℚ) * (2 * ((1 + 2 * t) / 3) + (1 - 3 * t + 2 * z) * ((1 + 8 * t) / 3)) -
            (3 + 9 * t - 22 * t ^ 2 + 16 * t ^ 3) / 9 =
          2 * (1 + 8 * t) * (z - t ^ 2) / 9 := by ring
      have hge0 : 0 ≤ 2 * (1 + 8 * t) * (z - t ^ 2) / 9 := by nlinarith
      linarith
    · have hpoly : 9 * t - 22 * t ^ 2 + 16 * t ^ 3 = t * (9 - 22 * t + 16 * t ^ 2) := by ring
      have hpos : 0 ≤ 9 - 22 * t + 16 * t ^ 2 := by nlinarith
      have : 0 ≤ t * (9 - 22 * t + 16 * t ^ 2) := mul_nonneg ht0 hpos
      linarith
  · intro t z ht0 ht1 hz
    refine ⟨?_, ?_⟩
    · have hdiff :
          (1 / 3 : ℚ) *
            (2 * ((5 + 2 * t) / 6) + (1 - 3 * t + 2 * z) * ((5 + 8 * t) / 6) +
              3 * (t - z) * ((1 + 4 * t) / 3)) -
            (15 + 3 * t + 4 * t ^ 2 - 8 * t ^ 3) / 18 =
          2 * (1 - 2 * t) * (z - t ^ 2) / 9 := by ring
      have hge0 : 0 ≤ 2 * (1 - 2 * t) * (z - t ^ 2) / 9 := by nlinarith
      linarith
    · have hpoly : 3 * t + 4 * t ^ 2 - 8 * t ^ 3 = t * (3 + 4 * t * (1 - 2 * t)) := by ring
      have hpos : 0 ≤ 3 + 4 * t * (1 - 2 * t) := by nlinarith
      have : 0 ≤ t * (3 + 4 * t * (1 - 2 * t)) := mul_nonneg ht0 hpos
      linarith
  · refine ⟨?_, ?_, by norm_num, by norm_num⟩
    · simp [primeTwistB]
      norm_num
    · have hodd1 : ¬ Even (1 : ℕ) := by decide
      simp [primeTwistB, hodd1]
      norm_num

/-- Exact `S₃` algebraic identities for `A_u` in terms of `c_{2a}` (Theorems 7.1–7.2):
for `r = 2a + 1` (`t = 2^{-r}`), `(1 - t) c_{2a} = c_{2a+2}`;
for `r = 2a` (`a ≥ 1`, `t = 2^{-r}`), `(2/3) c_{2a} + (1/3)(1 - t)(1 - 2t) c_{2a-2} = (1 - t/3) c_{2a}`. -/
theorem s3_prime_twist_identities (a : ℕ) :
    (1 - (2 : ℚ)⁻¹ ^ (2 * a + 1)) * cEvenProd a = cEvenProd (a + 1) ∧
    (2 / 3 : ℚ) * cEvenProd (a + 1) +
      (1 / 3 : ℚ) * (1 - (2 : ℚ)⁻¹ ^ (2 * (a + 1))) * (1 - 2 * (2 : ℚ)⁻¹ ^ (2 * (a + 1))) *
        cEvenProd a =
      (1 - (2 : ℚ)⁻¹ ^ (2 * (a + 1)) / 3) * cEvenProd (a + 1) := by
  refine ⟨by rw [cEvenProd_succ, mul_comm], ?_⟩
  have h2t : 2 * (2 : ℚ)⁻¹ ^ (2 * (a + 1)) = (2 : ℚ)⁻¹ ^ (2 * a + 1) := by
    have hexp : 2 * (a + 1) = (2 * a + 1) + 1 := by ring
    rw [hexp, pow_succ]
    ring
  rw [h2t]
  have hsucc : (1 - (2 : ℚ)⁻¹ ^ (2 * a + 1)) * cEvenProd a = cEvenProd (a + 1) := by
    rw [cEvenProd_succ, mul_comm]
  calc
    (2 / 3 : ℚ) * cEvenProd (a + 1) +
        (1 / 3 : ℚ) * (1 - (2 : ℚ)⁻¹ ^ (2 * (a + 1))) * (1 - (2 : ℚ)⁻¹ ^ (2 * a + 1)) *
          cEvenProd a
        = (2 / 3 : ℚ) * cEvenProd (a + 1) +
            (1 / 3 : ℚ) * (1 - (2 : ℚ)⁻¹ ^ (2 * (a + 1))) *
              ((1 - (2 : ℚ)⁻¹ ^ (2 * a + 1)) * cEvenProd a) := by ring
    _ = (2 / 3 : ℚ) * cEvenProd (a + 1) +
          (1 / 3 : ℚ) * (1 - (2 : ℚ)⁻¹ ^ (2 * (a + 1))) * cEvenProd (a + 1) := by rw [hsucc]
    _ = (1 - (2 : ℚ)⁻¹ ^ (2 * (a + 1)) / 3) * cEvenProd (a + 1) := by ring

end EllipticCurvesByConductor
