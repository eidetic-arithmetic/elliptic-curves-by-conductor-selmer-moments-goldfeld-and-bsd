module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Section 5: Dyadic Discriminant Congruence, Walsh Transform, Local Euler Masses, and Parity Balance

Unconditional machine-checked results for Section 5 (Lemma 5.3, Theorem 5.1, and Theorem 5.2):
- `dyadic_good_case2_mod8`: exact discriminant identity and mod-8 invariance for the second
  good dyadic family `(A, B) = (16a, 16b)` with `b ≡ 1 (mod 4)`.
- `walsh_involution`: general Walsh–Hadamard involution `W(W f) = 2^k f` on `(Fin k → Bool) → ℚ`.
- `dyadic_j0_walsh_transform`: exact Walsh transform `(1, 1/2, -1/2, -1/2)` and doubled
  multipliers `(2, 1, -1, -1)` for the `j = 0` mixture `1/2 Unif(𝔽₂²) + 1/2 δ_{(0,1)}`.
- `local_euler_mass_p2`, `local_euler_mass_p3`, `local_euler_mass_prime`: exact mass
  identities `I_p(1) = 1 - p⁻¹⁰` for `p = 2`, `p = 3`, and general `p ∈ ℚ \ {0, 1}`.
- `moment_phase_transition_exponents`: exact height-to-conductor moment phase transitions
  `q₀ = 1/12`, `q₁ = 1/2` (`j = 0`) and `q₀ = 2/21`, `q₁ = 1/3` (`j = 1728`) (Corollary 2.12).
- `parity_matching_consequences`: downstream average-rank (`< 0.89`), full-BSD (`> 5/6`),
  rank-0 (`> 1/5`), and rank-1 (`> 1/4`) bounds from any matching fraction `F ≥ 539146282 / 10^9`.
-/

namespace EllipticCurvesByConductor

open scoped BigOperators

/-! ### 1. Dyadic good-reduction discriminant congruence (Lemma 5.3) -/

/-- Short Weierstrass discriminant `Δ(A, B) = -16 (4 A³ + 27 B²)`. -/
def weierstrassDisc (A B : ℤ) : ℤ :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- For every `a, b ∈ ℤ` with `b ≡ 1 (mod 4)`, the second good dyadic family `(16a, 16b)`
satisfies `Δ(16a, 16b) = -2¹² (64a³ + 27b²)`, `(64a³ + 27b²) % 8 = 3`, and
`Δ(16a, 16b) / 2¹² ≡ 5 (mod 8)` identically. -/
theorem dyadic_good_case2_mod8 (a b : ℤ) (hb : b % 4 = 1) :
    weierstrassDisc (16 * a) (16 * b) = -(2 ^ 12 : ℤ) * (64 * a ^ 3 + 27 * b ^ 2) ∧
    (64 * a ^ 3 + 27 * b ^ 2) % 8 = 3 ∧
    (weierstrassDisc (16 * a) (16 * b) / (2 ^ 12 : ℤ)) % 8 = 5 := by
  have hdisc :
      weierstrassDisc (16 * a) (16 * b) = -(2 ^ 12 : ℤ) * (64 * a ^ 3 + 27 * b ^ 2) := by
    unfold weierstrassDisc
    ring
  have hdiv :
      weierstrassDisc (16 * a) (16 * b) / (2 ^ 12 : ℤ) = -(64 * a ^ 3 + 27 * b ^ 2) := by
    rw [hdisc]
    have hmul :
        -(2 ^ 12 : ℤ) * (64 * a ^ 3 + 27 * b ^ 2) =
          (2 ^ 12 : ℤ) * (-(64 * a ^ 3 + 27 * b ^ 2)) := by
      ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hb_repr : b = 4 * (b / 4) + 1 := by omega
  set k : ℤ := b / 4
  have hpoly :
      64 * a ^ 3 + 27 * b ^ 2 =
        8 * (8 * a ^ 3 + 54 * k ^ 2 + 27 * k + 3) + 3 := by
    rw [hb_repr]
    ring
  have hmod3 : (64 * a ^ 3 + 27 * b ^ 2) % 8 = 3 := by
    rw [hpoly]
    omega
  have hmod5 : (-(64 * a ^ 3 + 27 * b ^ 2)) % 8 = 5 := by
    rw [hpoly]
    omega
  exact ⟨hdisc, hmod3, by rw [hdiv]; exact hmod5⟩

/-- The unit discriminant `u = Δ(16a, 16b) / 2¹²` lies in `5 mod 8`, hence has `χ₋₄(u) = +1`
(`u % 4 = 1`, bit `0`) and `χ₈(u) = -1` (`u % 8 = 5`, bit `1`). -/
theorem dyadic_good_case2_characters (a b : ℤ) (hb : b % 4 = 1) :
    (weierstrassDisc (16 * a) (16 * b) / (2 ^ 12 : ℤ)) % 4 = 1 ∧
    (weierstrassDisc (16 * a) (16 * b) / (2 ^ 12 : ℤ)) % 8 = 5 := by
  have h5 := (dyadic_good_case2_mod8 a b hb).2.2
  exact ⟨by omega, h5⟩

/-! ### 2. Walsh–Hadamard transform on `𝔽₂ᵏ` and the `j = 0` mixture -/

/-- Coordinatewise sign `(-1)^(x · y)` for binary vectors `x, y : Fin k → Bool`. -/
def walshSign {k : ℕ} (x y : Fin k → Bool) : ℚ :=
  ∏ i : Fin k, if x i && y i then (-1 : ℚ) else 1

/-- Walsh–Hadamard transform on `(Fin k → Bool) → ℚ`. -/
def walsh {k : ℕ} (f : (Fin k → Bool) → ℚ) : (Fin k → Bool) → ℚ :=
  fun l => ∑ x : Fin k → Bool, walshSign l x * f x

theorem walshSign_symm {k : ℕ} (x y : Fin k → Bool) : walshSign x y = walshSign y x := by
  unfold walshSign
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [Bool.and_comm]

theorem walsh_orthogonality {k : ℕ} (a b : Fin k → Bool) :
    ∑ x : Fin k → Bool, walshSign a x * walshSign x b =
      if a = b then (2 : ℚ) ^ k else 0 := by
  have hmul :
      ∀ x : Fin k → Bool,
        walshSign a x * walshSign x b =
          ∏ i : Fin k,
            ((if a i && x i then (-1 : ℚ) else 1) *
              (if x i && b i then (-1 : ℚ) else 1)) := by
    intro x
    unfold walshSign
    rw [← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun (i : Fin k) (t : Bool) =>
    (if a i && t then (-1 : ℚ) else 1) * (if t && b i then (-1 : ℚ) else 1))]
  have hfactor :
      ∀ i : Fin k,
        (∑ t : Bool,
          (if a i && t then (-1 : ℚ) else 1) * (if t && b i then (-1 : ℚ) else 1)) =
        if a i = b i then (2 : ℚ) else 0 := by
    intro i
    cases ha : a i <;> cases hb : b i <;> simp
    norm_num
  simp_rw [hfactor]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right_iff.mpr (fun h => (hab h).elim)]
    have hne : ∃ i : Fin k, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [ite_eq_right_iff.mpr (fun h => (hi₀ h).elim)]

/-- The Walsh–Hadamard transform on `𝔽₂ᵏ → ℚ` is an involution up to `2ᵏ`: `W(W f) = 2ᵏ f`. -/
theorem walsh_involution {k : ℕ} (f : (Fin k → Bool) → ℚ) (a : Fin k → Bool) :
    walsh (walsh f) a = (2 : ℚ) ^ k * f a := by
  unfold walsh
  calc
    ∑ y : Fin k → Bool, walshSign a y * ∑ x : Fin k → Bool, walshSign y x * f x
        = ∑ y : Fin k → Bool, ∑ x : Fin k → Bool, (walshSign a y * walshSign y x) * f x := by
            refine Finset.sum_congr rfl ?_
            intro y _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro x _
            ring
    _ = ∑ x : Fin k → Bool, (∑ y : Fin k → Bool, walshSign a y * walshSign y x) * f x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [Finset.sum_mul]
    _ = ∑ x : Fin k → Bool, (if a = x then (2 : ℚ) ^ k else 0) * f x := by
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [walsh_orthogonality]
    _ = (2 : ℚ) ^ k * f a := by
            simp

/-- The `j = 0` good dyadic distribution `1/2 Unif(𝔽₂²) + 1/2 δ_{(0,1)}`,
with weights `(1/8, 5/8, 1/8, 1/8)` on `((0,0), (0,1), (1,0), (1,1))`. -/
def j0Mixture (x : Fin 2 → Bool) : ℚ :=
  (1 / 8 : ℚ) + if x = ![false, true] then (1 / 2 : ℚ) else 0

private lemma fin2_bool_sum (g : (Fin 2 → Bool) → ℚ) :
    ∑ x : Fin 2 → Bool, g x =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun x => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        cases p
        rfl }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  simp [e]
  ring

theorem j0Mixture_weights :
    j0Mixture ![false, false] = 1 / 8 ∧
    j0Mixture ![false, true] = 5 / 8 ∧
    j0Mixture ![true, false] = 1 / 8 ∧
    j0Mixture ![true, true] = 1 / 8 := by
  have h00 : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h
    have := congrFun h 1
    simp at this
  have h10 : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h
    have := congrFun h 0
    simp at this
  have h11 : (![true, true] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h
    have := congrFun h 0
    simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [j0Mixture, h00]
  · simp [j0Mixture]; norm_num
  · simp [j0Mixture, h10]
  · simp [j0Mixture, h11]

theorem j0Mixture_prob :
    (∀ x : Fin 2 → Bool, 0 ≤ j0Mixture x) ∧
    (∑ x : Fin 2 → Bool, j0Mixture x = 1) := by
  refine ⟨?_, ?_⟩
  · intro x
    unfold j0Mixture
    split_ifs <;> norm_num
  · rw [fin2_bool_sum]
    rcases j0Mixture_weights with ⟨h00, h01, h10, h11⟩
    rw [h00, h01, h10, h11]
    norm_num

/-- Exact Walsh transform of `j0Mixture = 1/2 Unif(𝔽₂²) + 1/2 δ_{(0,1)}`:
in little-endian frequency order `((0,0), (1,0), (0,1), (1,1))`, the Walsh values are
`(1, +1/2, -1/2, -1/2)` and the doubled multipliers are `(2, +1, -1, -1)`. -/
theorem dyadic_j0_walsh_transform :
    walsh j0Mixture ![false, false] = 1 ∧
    walsh j0Mixture ![true, false] = 1 / 2 ∧
    walsh j0Mixture ![false, true] = -(1 / 2) ∧
    walsh j0Mixture ![true, true] = -(1 / 2) ∧
    2 * walsh j0Mixture ![false, false] = 2 ∧
    2 * walsh j0Mixture ![true, false] = 1 ∧
    2 * walsh j0Mixture ![false, true] = -1 ∧
    2 * walsh j0Mixture ![true, true] = -1 := by
  rcases j0Mixture_weights with ⟨h00, h01, h10, h11⟩
  have hw00 : walsh j0Mixture ![false, false] = 1 := by
    unfold walsh
    rw [fin2_bool_sum, h00, h01, h10, h11]
    simp [walshSign, Fin.prod_univ_two]
    norm_num
  have hw10 : walsh j0Mixture ![true, false] = 1 / 2 := by
    unfold walsh
    rw [fin2_bool_sum, h00, h01, h10, h11]
    simp [walshSign, Fin.prod_univ_two]
    norm_num
  have hw01 : walsh j0Mixture ![false, true] = -(1 / 2) := by
    unfold walsh
    rw [fin2_bool_sum, h00, h01, h10, h11]
    simp [walshSign, Fin.prod_univ_two]
    norm_num
  have hw11 : walsh j0Mixture ![true, true] = -(1 / 2) := by
    unfold walsh
    rw [fin2_bool_sum, h00, h01, h10, h11]
    simp [walshSign, Fin.prod_univ_two]
    norm_num
  refine ⟨hw00, hw10, hw01, hw11, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### 3. Local Euler mass generating functions `I_p(x)` at `x = 1` -/

/-- Local exponent-mass generating function `I₂(x)` at `p = 2`. -/
def localEuler2 (x : ℚ) : ℚ :=
  (4096 + 2048 * x + 1024 * x ^ 2 + 512 * x ^ 4 + 128 * x ^ 5 + 192 * x ^ 6 +
    96 * x ^ 7 + 48 * x ^ 8 + 8 * x ^ 9 + 4 * x ^ 10 + 2 * x ^ 11 + 21 * x ^ 12) / 8192 +
    (5 / 2 : ℚ) * (x ^ 13 / (2 ^ 13 * (1 - x / 2)))

/-- Local exponent-mass generating function `I₃(x)` at `p = 3`. -/
def localEuler3 (x : ℚ) : ℚ :=
  8 / 9 + 2 / 27 * x + 2 / 81 * x ^ 2 + 2 / 243 * x ^ 4 +
    4 / 3 ^ 7 * x ^ 5 + 10 / 3 ^ 8 * x ^ 6 + 10 / 3 ^ 9 * x ^ 7 + 10 / 3 ^ 10 * x ^ 8 +
    4 / 3 ^ 11 * x ^ 9 + 4 / 3 ^ 12 * x ^ 10 + 4 / 3 ^ 13 * x ^ 11 + 148 / 3 ^ 14 * x ^ 12 +
    (40 / 9 : ℚ) * (x ^ 13 / (3 ^ 13 * (1 - x / 3)))

/-- Local exponent-mass generating function `I_p(x)` at any prime `p ≥ 5`. -/
def localEulerPrime (p x : ℚ) : ℚ :=
  let z := p⁻¹
  let y := x / p
  (1 - z ^ 2) +
    z * (1 - z) *
      (y + y ^ 2 + (1 - z) * y ^ 3 + (2 - z) * y ^ 4 + (2 - 2 * z) * y ^ 5 +
        (3 - 2 * z) * y ^ 6 + (3 - 2 * z) * y ^ 7 + (3 - 2 * z) * y ^ 8 +
        (2 - 2 * z) * (y ^ 9 / (1 - y)))

theorem local_euler_mass_p2 : localEuler2 1 = 1 - (2 : ℚ)⁻¹ ^ 10 := by
  unfold localEuler2
  norm_num

theorem local_euler_mass_p3 : localEuler3 1 = 1 - (3 : ℚ)⁻¹ ^ 10 := by
  unfold localEuler3
  norm_num

theorem local_euler_mass_prime (p : ℚ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    localEulerPrime p 1 = 1 - p⁻¹ ^ 10 := by
  unfold localEulerPrime
  have h1 : (1 : ℚ) - 1 / p ≠ 0 := by
    intro h
    have h2 : (1 : ℚ) / p = 1 := (sub_eq_zero.mp h).symm
    have h3 : (1 : ℚ) = p := by
      have := congrArg (· * p) h2
      rw [div_mul_cancel₀ _ hp0, one_mul] at this
      exact this
    exact hp1 h3.symm
  field_simp [hp0, h1]
  ring

/-! ### 3b. Section 2, Corollary 2.12: Height-to-conductor moment phase transitions -/

/-- Exact phase-transition exponents in Corollary 2.12 (Theorem A(iii)):
comparing the generic conductor exponent `5/6` against the exceptional-twist exponent
`(1 + (h*e - 2)*q) / 2` gives `q₀ = 2 / (3 * (h*e - 2))` (`1/12` for `j = 0`, `(e, h) = (5, 2)`;
`2/21` for `j = 1728`, `(e, h) = (3, 3)`), and comparing `5 * q` against `(1 + (h*e - 2)*q) / 2`
gives the upper validity threshold `q₁ = 1 / (12 - h*e)` (`1/2` for `j = 0`; `1/3` for `j = 1728`),
with strict ordering `1/12 < 2/21 < 1/6 < 1/3 < 1/2`. -/
theorem moment_phase_transition_exponents :
    (∀ q : ℚ, (1 + (2 * 5 - 2) * q) / 2 = 5 / 6 ↔ q = 1 / 12) ∧
    (∀ q : ℚ, (1 + (3 * 3 - 2) * q) / 2 = 5 / 6 ↔ q = 2 / 21) ∧
    (∀ q : ℚ, 5 * q < (1 + (2 * 5 - 2) * q) / 2 ↔ q < 1 / 2) ∧
    (∀ q : ℚ, 5 * q < (1 + (3 * 3 - 2) * q) / 2 ↔ q < 1 / 3) ∧
    ((1 / 12 : ℚ) < 2 / 21 ∧ (2 / 21 : ℚ) < 1 / 6 ∧ (1 / 6 : ℚ) < 1 / 3 ∧ (1 / 3 : ℚ) < 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro q; constructor <;> intro h <;> linarith
  · intro q; constructor <;> intro h <;> linarith
  · intro q; constructor <;> intro h <;> linarith
  · intro q; constructor <;> intro h <;> linarith

/-! ### 4. Parity-split 5-Selmer bounds and Theorem 5.1 consequences -/

/-- Base `5^r` cost on even (`1`) and odd (`5`) ranks. -/
def parityBase5 (r : ℕ) : ℕ :=
  if Even r then 1 else 5

/-- On even ranks `r`, `12 r ≤ 5^r - 1` and `24 · 1_{r ≥ 2} ≤ 5^r - 1`. -/
theorem five_selmer_even_excess (r : ℕ) (he : Even r) :
    12 * r + 1 ≤ 5 ^ r ∧ 24 * (if 2 ≤ r then 1 else 0) + 1 ≤ 5 ^ r := by
  rcases he with ⟨k, rfl⟩
  have hpow : ∀ m : ℕ, 24 * m + 1 ≤ 25 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : 25 ^ (m + 1) = 25 * 25 ^ m := by ring
      omega
  have h5 : 5 ^ (k + k) = 25 ^ k := by
    have : k + k = 2 * k := by ring
    rw [this, pow_mul]
    norm_num
  rw [h5]
  refine ⟨?_, ?_⟩
  · have := hpow k
    omega
  · by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have h2 : 2 ≤ k + k := by omega
      simp [h2]
      have := hpow k
      omega

/-- On odd ranks `r`, `12 (r - 1) ≤ 5^r - 5` and `120 · 1_{r ≥ 3} ≤ 5^r - 5`. -/
theorem five_selmer_odd_excess (r : ℕ) (ho : Odd r) :
    12 * (r - 1) + 5 ≤ 5 ^ r ∧ 120 * (if 3 ≤ r then 1 else 0) + 5 ≤ 5 ^ r := by
  rcases ho with ⟨k, rfl⟩
  have hpow : ∀ m : ℕ, 120 * m + 5 ≤ 5 * 25 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have : 5 * 25 ^ (m + 1) = 25 * (5 * 25 ^ m) := by ring
      omega
  have h5 : 5 ^ (2 * k + 1) = 5 * 25 ^ k := by
    rw [pow_succ, pow_mul]
    ring
  rw [h5]
  refine ⟨?_, ?_⟩
  · have := hpow k
    omega
  · by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have h3 : 3 ≤ 2 * k + 1 := by omega
      simp [h3]
      have := hpow k
      omega

/-- Consequences of any root-number matching fraction `F > 539 / 1000` (Theorem 5.1). -/
theorem parity_matching_from_F_gt_539 (F : ℚ) (hF : (539 : ℚ) / 1000 < F) :
    21 / 20 - (3 / 10) * F < 89 / 100 ∧
    5 / 6 < 19 / 24 + F / 12 ∧
    1 / 5 < (3 / 8) * F ∧
    1 / 4 < (19 / 40) * F := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Consequences of the exact-arithmetic certified matching fraction
`F ≥ 539146282 / 10^9` (Theorems 5.1 and 5.2). -/
theorem parity_matching_consequences (F : ℚ) (hF : (539146282 : ℚ) / 10 ^ 9 ≤ F) :
    (539 : ℚ) / 1000 < F ∧
    21 / 20 - (3 / 10) * F < 89 / 100 ∧
    5 / 6 < 19 / 24 + F / 12 ∧
    1 / 5 < (3 / 8) * F ∧
    1 / 4 < (19 / 40) * F := by
  have hgt : (539 : ℚ) / 1000 < F := by linarith
  exact ⟨hgt, parity_matching_from_F_gt_539 F hgt⟩

end EllipticCurvesByConductor
