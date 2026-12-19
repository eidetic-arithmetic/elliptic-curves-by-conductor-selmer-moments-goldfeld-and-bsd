module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic

@[expose] public section

/-!
# Sections 3 & 4: 5-Selmer Rank/Corank Bounds and Geometry-of-Numbers Algebraic Core

Unconditional machine-checked results for Sections 3 and 4:
- `five_selmer_rank_linear_bound`: `∀ r : ℕ, 20 * r ≤ 5 ^ r + 15` (Corollary 3.2).
- `five_selmer_corank_indicator_bound`: `∀ s : ℕ, 1 + 24 * (if 2 ≤ s then 1 else 0) ≤ 5 ^ s`
  (Corollary 3.2).
- `five_selmer_avg_rank_and_corank`: finite-distribution deduction of `𝔼[r] ≤ 21/20` and
  `ℙ(r ≤ 1) ≥ 19/24` from `𝔼[5^r] ≤ 6`.
- `lemma_4_8_symmetric_similitude` & `lemma_4_8_isotropic_plane_vanishing`: the plus-sign
  identity `vᵀ A T_B² v = (T_B v)ᵀ A (T_B v)` and isotropic-plane vanishing (Lemma 4.8).
- `lemma_4_9_local_orbit_table`: exact 7-column local `G₂`-orbit upper bound matching
  `|E[2](ℚ_p)|` via the action of the local decomposition group on the 3 pairings of `Fin 4`
  (Lemma 4.9).
-/

namespace EllipticCurvesByConductor

open scoped BigOperators Matrix

/-! ### 1. Section 3: 5-Selmer rank and corank inequalities (Corollary 3.2) -/

/-- Exact linear upper bound for rank in terms of `5^r`: `20 r ≤ 5^r + 15` for all `r : ℕ`,
with equality at `r = 1` and `r = 2`. -/
theorem five_selmer_rank_linear_bound (r : ℕ) : 20 * r ≤ 5 ^ r + 15 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    match r with
    | 0 => norm_num
    | 1 => norm_num
    | n + 2 =>
      have hpow : 5 ^ (n + 2 + 1) = 5 * 5 ^ (n + 2) := by ring
      omega

/-- Exact indicator bound for corank `≥ 2` in terms of `5^s`:
`1 + 24 · 1_{s ≥ 2} ≤ 5^s` for all `s : ℕ`. -/
theorem five_selmer_corank_indicator_bound (s : ℕ) :
    1 + 24 * (if 2 ≤ s then 1 else 0) ≤ 5 ^ s := by
  match s with
  | 0 => norm_num
  | 1 => norm_num
  | n + 2 =>
    have h2 : 2 ≤ n + 2 := by omega
    simp only [h2, ↓reduceIte]
    have hpos : 1 ≤ 5 ^ n := Nat.one_le_pow n 5 (by norm_num)
    have hpow : 5 ^ (n + 2) = 25 * 5 ^ n := by ring
    omega

/-- Finite-distribution consequence of Corollary 3.2: for any finite probability distribution
of ranks `r : ι → ℕ` with `𝔼[5^r] ≤ 6`, we have `𝔼[r] ≤ 21/20` and `ℙ(r ≤ 1) ≥ 19/24`. -/
theorem five_selmer_avg_rank_and_corank {ι : Type*} [Fintype ι]
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (r : ι → ℕ) (hmom : ∑ i, w i * (5 : ℚ) ^ (r i) ≤ 6) :
    (∑ i, w i * (r i : ℚ)) ≤ 21 / 20 ∧
    (19 / 24 : ℚ) ≤ ∑ i, if r i ≤ 1 then w i else 0 := by
  have hrank : (∑ i, w i * (r i : ℚ)) ≤ 21 / 20 := by
    have hstep :
        ∑ i, w i * (20 * (r i : ℚ)) ≤ ∑ i, w i * ((5 : ℚ) ^ (r i) + 15) := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      have hnat : (20 * r i : ℕ) ≤ 5 ^ (r i) + 15 := five_selmer_rank_linear_bound (r i)
      exact_mod_cast hnat
    have hlhs : ∑ i, w i * (20 * (r i : ℚ)) = 20 * ∑ i, w i * (r i : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have hrhs : ∑ i, w i * ((5 : ℚ) ^ (r i) + 15) =
        (∑ i, w i * (5 : ℚ) ^ (r i)) + 15 := by
      calc
        ∑ i, w i * ((5 : ℚ) ^ (r i) + 15)
            = (∑ i, w i * (5 : ℚ) ^ (r i)) + ∑ i, w i * 15 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro i _
                ring
        _ = (∑ i, w i * (5 : ℚ) ^ (r i)) + (∑ i, w i) * 15 := by
                rw [Finset.sum_mul]
        _ = (∑ i, w i * (5 : ℚ) ^ (r i)) + 15 := by
                rw [hsum]; ring
    linarith
  have hcorank : (19 / 24 : ℚ) ≤ ∑ i, if r i ≤ 1 then w i else 0 := by
    have hstep :
        ∑ i, w i * (1 + 24 * (if 2 ≤ r i then (1 : ℚ) else 0)) ≤
          ∑ i, w i * (5 : ℚ) ^ (r i) := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      have hnat := five_selmer_corank_indicator_bound (r i)
      by_cases h2 : 2 ≤ r i
      · simp only [h2, ↓reduceIte] at hnat ⊢
        exact_mod_cast hnat
      · simp only [h2, ↓reduceIte] at hnat ⊢
        exact_mod_cast hnat
    have hsplit :
        (∑ i, if r i ≤ 1 then w i else 0) + (∑ i, if 2 ≤ r i then w i else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ i, ((if r i ≤ 1 then w i else 0) + (if 2 ≤ r i then w i else 0))
            = ∑ i, w i := by
                refine Finset.sum_congr rfl ?_
                intro i _
                by_cases h1 : r i ≤ 1
                · have h2 : ¬ 2 ≤ r i := by omega
                  simp [h1, h2]
                · have h2 : 2 ≤ r i := by omega
                  simp [h1, h2]
        _ = 1 := hsum
    have hlhs :
        ∑ i, w i * (1 + 24 * (if 2 ≤ r i then (1 : ℚ) else 0)) =
          1 + 24 * ∑ i, if 2 ≤ r i then w i else 0 := by
      calc
        ∑ i, w i * (1 + 24 * (if 2 ≤ r i then (1 : ℚ) else 0))
            = (∑ i, w i) + 24 * ∑ i, if 2 ≤ r i then w i else 0 := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro i _
                split_ifs <;> ring
        _ = 1 + 24 * ∑ i, if 2 ≤ r i then w i else 0 := by rw [hsum]
    linarith
  exact ⟨hrank, hcorank⟩

/-! ### 2. Section 4, Lemma 4.8: Symmetric similitude identity -/

/-- If `A` and `B` are symmetric matrices and `A * T_B = -B`, then `T_B` is `A`-self-adjoint:
`T_Bᵀ * A = A * T_B`. -/
theorem similitude_self_adjoint {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R]
    (A B T_B : Matrix n n R)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAT : A * T_B = -B) :
    T_Bᵀ * A = A * T_B := by
  calc
    T_Bᵀ * A = T_Bᵀ * Aᵀ := by rw [hA.eq]
    _ = (A * T_B)ᵀ := by rw [Matrix.transpose_mul]
    _ = (-B)ᵀ := by rw [hAT]
    _ = -Bᵀ := by rw [Matrix.transpose_neg]
    _ = -B := by rw [hB.eq]
    _ = A * T_B := hAT.symm

/-- Lemma 4.8: for symmetric `4 × 4` matrices `A, B` and `T_B` with
`A * T_B = -B`, every vector `v` satisfies `vᵀ A T_B² v = (T_B v)ᵀ A (T_B v)`. -/
theorem lemma_4_8_symmetric_similitude {R : Type*} [CommRing R]
    (A B T_B : Matrix (Fin 4) (Fin 4) R)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAT : A * T_B = -B) (v : Fin 4 → R) :
    dotProduct v ((A * (T_B * T_B)).mulVec v) =
      dotProduct (T_B.mulVec v) (A.mulVec (T_B.mulVec v)) := by
  have hself : T_Bᵀ * A = A * T_B := similitude_self_adjoint A B T_B hA hB hAT
  calc
    dotProduct v ((A * (T_B * T_B)).mulVec v)
        = dotProduct v (((A * T_B) * T_B).mulVec v) := by rw [Matrix.mul_assoc]
    _ = dotProduct v ((A * T_B).mulVec (T_B.mulVec v)) := by rw [← Matrix.mulVec_mulVec]
    _ = dotProduct v ((T_Bᵀ * A).mulVec (T_B.mulVec v)) := by rw [hself]
    _ = dotProduct v (T_Bᵀ.mulVec (A.mulVec (T_B.mulVec v))) := by rw [← Matrix.mulVec_mulVec]
    _ = dotProduct (v ᵥ* T_Bᵀ) (A.mulVec (T_B.mulVec v)) := by rw [Matrix.dotProduct_mulVec]
    _ = dotProduct (T_B.mulVec v) (A.mulVec (T_B.mulVec v)) := by rw [Matrix.vecMul_transpose]

/-- Full isotropic-plane vanishing of Lemma 4.8: if `v` lies in a totally `A`-isotropic
subspace `W`, satisfies `vᵀ B v = 0`, and satisfies `T_B v ∈ W`, then all three vanishing
equations `vᵀ A T_B^i v = 0` (`i = 0, 1, 2`) hold. -/
theorem lemma_4_8_isotropic_plane_vanishing {R : Type*} [CommRing R]
    (A B T_B : Matrix (Fin 4) (Fin 4) R)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAT : A * T_B = -B)
    (W : Submodule R (Fin 4 → R))
    (hW : ∀ x ∈ W, ∀ y ∈ W, dotProduct x (A.mulVec y) = 0)
    (v : Fin 4 → R) (hv : v ∈ W) (hvB : dotProduct v (B.mulVec v) = 0)
    (hTv : T_B.mulVec v ∈ W) :
    dotProduct v (A.mulVec v) = 0 ∧
    dotProduct v ((A * T_B).mulVec v) = 0 ∧
    dotProduct v ((A * (T_B * T_B)).mulVec v) = 0 := by
  refine ⟨hW v hv v hv, ?_, ?_⟩
  · rw [hAT, Matrix.neg_mulVec, dotProduct_neg, hvB, neg_zero]
  · rw [lemma_4_8_symmetric_similitude A B T_B hA hB hAT v]
    exact hW (T_B.mulVec v) hTv (T_B.mulVec v) hTv

/-! ### 3. Section 4, Lemma 4.9: Local `G₂`-orbit cardinality table across all 7 splitting types -/

/-- The seven splitting types of a degree-4 étale `ℚ_p`-algebra `K_g` with `v_p(disc f) ≤ 1`
appearing in Lemma 4.9. -/
inductive QuarticSplittingType : Type
  | s1111
  | s112
  | s13
  | s4
  | s22
  | s1sq11
  | s1sq2
  deriving DecidableEq, Repr

/-- Ramification/residue-degree pairs `(e_j, f_j)` for each of the seven splitting types. -/
def ramificationFactors : QuarticSplittingType → List (ℕ × ℕ)
  | .s1111  => [(1, 1), (1, 1), (1, 1), (1, 1)]
  | .s112   => [(1, 1), (1, 1), (1, 2)]
  | .s13    => [(1, 1), (1, 3)]
  | .s4     => [(1, 4)]
  | .s22    => [(1, 2), (1, 2)]
  | .s1sq11 => [(2, 1), (1, 1), (1, 1)]
  | .s1sq2  => [(2, 1), (1, 2)]

/-- Every splitting type in Lemma 4.9 has total degree `∑ e_j f_j = 4`. -/
theorem splitting_degree_sum_four (t : QuarticSplittingType) :
    (ramificationFactors t).foldl (fun acc ef => acc + ef.1 * ef.2) 0 = 4 := by
  cases t <;> rfl

/-- The exact local `K_{2p}`-orbit upper bound from the proof of Lemma 4.9:
- `|Rˣ / (Rˣ)²| = 2^r` (`r = factors.length`),
- norm surjectivity gives `2^{r-1}` classes of `u`,
- scalar nonsquare `s` divides by `2` iff some residue degree `f_j` is odd,
- the sign of `ε` multiplies by `2` iff every local degree `e_j f_j` is even. -/
def g2OrbitUpperBound (factors : List (ℕ × ℕ)) : ℕ :=
  let r := factors.length
  let hasOddF := factors.any (fun ef => ef.2 % 2 = 1)
  let allDegEven := factors.all (fun ef => (ef.1 * ef.2) % 2 = 0)
  (2 ^ (r - 1) * (if allDegEven then 2 else 1)) / (if hasOddF then 2 else 1)

/-- The three unordered partitions of `{0, 1, 2, 3}` into two pairs (the roots of the
resolvent cubic, corresponding to the three nonzero points of `E[2]`). -/
inductive QuarticPairing : Type
  | p01_23   -- {{0,1}, {2,3}}
  | p02_13   -- {{0,2}, {1,3}}
  | p03_12   -- {{0,3}, {1,2}}
  deriving DecidableEq

/-- Action of a permutation `σ : Fin 4 → Fin 4` on the three pairings of `Fin 4`:
two elements `{a, b}` stay in the same pair iff `σ 0` and `σ i` belong to the same pair. -/
def actPairing (σ : Fin 4 → Fin 4) (p : QuarticPairing) : QuarticPairing :=
  let partner0 : Fin 4 :=
    match p with
    | .p01_23 => 1
    | .p02_13 => 2
    | .p03_12 => 3
  -- Locate which element shares a pair with `0` after applying `σ`:
  let a := σ 0
  let b := σ partner0
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then .p01_23
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then .p02_13
  else .p03_12

/-- Generators of the local decomposition group acting on the 4 roots `Fin 4`
for each of the seven splitting types. -/
def localGaloisGenerators : QuarticSplittingType → List (Fin 4 → Fin 4)
  | .s1111  => []
  | .s112   => [![0, 1, 3, 2]]
  | .s13    => [![0, 2, 3, 1]]
  | .s4     => [![1, 2, 3, 0]]
  | .s22    => [![1, 0, 3, 2]]
  | .s1sq11 => [![1, 0, 2, 3]]
  | .s1sq2  => [![1, 0, 2, 3], ![0, 1, 3, 2]]

/-- `|E[2](ℚ_p)| = 1 + #{pairings fixed by all local Galois generators}`. -/
def twoTorsionCard (t : QuarticSplittingType) : ℕ :=
  let gens := localGaloisGenerators t
  let allPairings : List QuarticPairing := [.p01_23, .p02_13, .p03_12]
  1 + (allPairings.filter (fun p => gens.all (fun σ => actPairing σ p == p))).length

/-- Lemma 4.9 (exact 7-column local `G₂`-orbit table): for every splitting type `t`, the
`K_{2p}`-orbit upper bound from the unit-norm-sign count equals `|E[2](ℚ_p)|` computed from
the resolvent cubic, matching all seven columns `(4, 2, 1, 2, 4, 2, 2)`. -/
theorem lemma_4_9_local_orbit_table :
    (∀ t : QuarticSplittingType,
      g2OrbitUpperBound (ramificationFactors t) = twoTorsionCard t) ∧
    g2OrbitUpperBound (ramificationFactors .s1111) = 4 ∧
    g2OrbitUpperBound (ramificationFactors .s112) = 2 ∧
    g2OrbitUpperBound (ramificationFactors .s13) = 1 ∧
    g2OrbitUpperBound (ramificationFactors .s4) = 2 ∧
    g2OrbitUpperBound (ramificationFactors .s22) = 4 ∧
    g2OrbitUpperBound (ramificationFactors .s1sq11) = 2 ∧
    g2OrbitUpperBound (ramificationFactors .s1sq2) = 2 := by
  refine ⟨fun t => by cases t <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end EllipticCurvesByConductor
