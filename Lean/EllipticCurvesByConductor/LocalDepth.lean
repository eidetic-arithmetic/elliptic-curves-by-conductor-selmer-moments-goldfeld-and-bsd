module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Appendix B, Lemma B.1: Polynomial Gauss Valuation and Local Evaluation Depth

Unconditional machine-checked formalization of Lemma B.1 for multivariate polynomials
`F ∈ ℤ[x₁, …, x_D]` at any prime `p`:
- `gaussVal` and `le_gaussVal_iff`: `p`-adic Gauss valuation characterization via divisibility
  of all coefficients by `p^r`.
- `gauss_valuation_additive`: Gauss's lemma `gaussVal p (G₁ * G₂) = gaussVal p G₁ + gaussVal p G₂`
  for all nonzero `G₁, G₂ ∈ MvPolynomial σ ℤ`.
- `localGaussVal_congr_mod`: ultrametric invariance modulo `p^ℓ` (`x' ≡ x mod p^ℓ`).
- `localGaussVal_mono`, `localGaussVal_strictMono_lt_depth`, `localGaussVal_eq_eval_of_depth_le`:
  monotonicity, strict increase below `localEvalDepth`, and stabilization at `v_p(F(x))`.
- `localEvalDepth_le_eval`, `localEvalDepth_const_mul`: `a_p(F, x) ≤ v_p(F(x))` and
  `a_p(c F, x) = a_p(F, x)` for `c ≠ 0`.
- `localGaussVal_mul` and `localEvalDepth_mul`: additivity of `r_p` on products and
  `a_p(F₁ F₂, x) = max (a_p(F₁, x)) (a_p(F₂, x))`.
-/

namespace EllipticCurvesByConductor

open scoped BigOperators
open MvPolynomial

section GaussValuation

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic Gauss valuation of a multivariate integer polynomial `G`: the minimum of
`v_p(G.coeff α)` over `α ∈ G.support` (and `0` if `G = 0`). -/
noncomputable def gaussVal {σ : Type*} (G : MvPolynomial σ ℤ) : ℕ :=
  open Classical in
  if h : G.support.Nonempty then
    (G.support.image (fun α => padicValInt p (G.coeff α))).min' (h.image _)
  else
    0

/-- Characterization of `gaussVal`: for nonzero `G`, `r ≤ gaussVal p G` iff `p^r` divides
every coefficient of `G`. -/
theorem le_gaussVal_iff {σ : Type*} {G : MvPolynomial σ ℤ} (hG : G ≠ 0) (r : ℕ) :
    r ≤ gaussVal p G ↔ ∀ α : σ →₀ ℕ, (p : ℤ) ^ r ∣ G.coeff α := by
  classical
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  unfold gaussVal
  simp only [hne, ↓reduceDIte, Finset.le_min'_iff]
  constructor
  · intro h α
    by_cases hα : G.coeff α = 0
    · rw [hα]; exact dvd_zero _
    · have hmem : α ∈ G.support := MvPolynomial.mem_support_iff.mpr hα
      have hle : r ≤ padicValInt p (G.coeff α) :=
        h (padicValInt p (G.coeff α)) (Finset.mem_image_of_mem _ hmem)
      exact (padicValInt_dvd_iff (p := p) r (G.coeff α)).mpr (Or.inr hle)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨α, hα, rfl⟩
    have hcoeff : G.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    have hdvd := h α
    rcases (padicValInt_dvd_iff (p := p) r (G.coeff α)).mp hdvd with h0 | hle
    · exact absurd h0 hcoeff
    · exact hle

omit hp in
/-- If `(p : ℤ) ^ r` divides every coefficient of `G`, then `G = C ((p : ℤ) ^ r) * H` for
an integral polynomial `H`. -/
theorem exists_C_pow_mul_of_dvd_coeff {σ : Type*} (G : MvPolynomial σ ℤ) (r : ℕ)
    (h : ∀ α : σ →₀ ℕ, (p : ℤ) ^ r ∣ G.coeff α) :
    ∃ H : MvPolynomial σ ℤ, G = MvPolynomial.C ((p : ℤ) ^ r) * H := by
  classical
  refine ⟨∑ α ∈ G.support, MvPolynomial.monomial α (G.coeff α / (p : ℤ) ^ r), ?_⟩
  ext α
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ G.support
  · rw [Finset.sum_eq_single α]
    · simp only [ite_true]
      exact (Int.mul_ediv_cancel' (h α)).symm
    · intro β _ hβα
      simp [hβα]
    · intro hnot
      exact absurd hα hnot
  · have hzero : G.coeff α = 0 := by
      by_contra hnz
      exact hα (MvPolynomial.mem_support_iff.mpr hnz)
    rw [Finset.sum_eq_zero]
    · simp [hzero]
    · intro β hβ
      have hne : β ≠ α := fun heq => hα (heq ▸ hβ)
      simp [hne]

/-- Gauss's lemma for multivariate integer polynomials: for all nonzero `G₁, G₂`,
`gaussVal p (G₁ * G₂) = gaussVal p G₁ + gaussVal p G₂`. -/
theorem gauss_valuation_additive {σ : Type*} {G₁ G₂ : MvPolynomial σ ℤ}
    (h₁ : G₁ ≠ 0) (h₂ : G₂ ≠ 0) :
    gaussVal p (G₁ * G₂) = gaussVal p G₁ + gaussVal p G₂ := by
  have h₁₂ : G₁ * G₂ ≠ 0 := mul_ne_zero h₁ h₂
  set r₁ := gaussVal p G₁
  set r₂ := gaussVal p G₂
  have hdvd₁ : ∀ α, (p : ℤ) ^ r₁ ∣ G₁.coeff α := (le_gaussVal_iff p h₁ r₁).mp le_rfl
  have hdvd₂ : ∀ α, (p : ℤ) ^ r₂ ∣ G₂.coeff α := (le_gaussVal_iff p h₂ r₂).mp le_rfl
  rcases exists_C_pow_mul_of_dvd_coeff p G₁ r₁ hdvd₁ with ⟨H₁, hH₁⟩
  rcases exists_C_pow_mul_of_dvd_coeff p G₂ r₂ hdvd₂ with ⟨H₂, hH₂⟩
  have hprod : G₁ * G₂ = MvPolynomial.C ((p : ℤ) ^ (r₁ + r₂)) * (H₁ * H₂) := by
    rw [hH₁, hH₂, pow_add, map_mul]
    ring
  have hge : r₁ + r₂ ≤ gaussVal p (G₁ * G₂) := by
    rw [le_gaussVal_iff p h₁₂]
    intro α
    rw [hprod, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hlt : ¬ (r₁ + r₂ + 1 ≤ gaussVal p (G₁ * G₂)) := by
    intro hle
    have hdvd_prod : ∀ α, (p : ℤ) ^ (r₁ + r₂ + 1) ∣ (G₁ * G₂).coeff α :=
      (le_gaussVal_iff p h₁₂ _).mp hle
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (r₁ + r₂) := by
      have : 0 < p := hp.out.pos
      positivity
    have hdvd_H : ∀ α, (p : ℤ) ∣ (H₁ * H₂).coeff α := by
      intro α
      have hα := hdvd_prod α
      rw [hprod, MvPolynomial.coeff_C_mul, pow_succ] at hα
      exact (mul_dvd_mul_iff_left (ne_of_gt hp_pos)).mp hα
    let φ : MvPolynomial σ ℤ →+* MvPolynomial σ (ZMod p) :=
      MvPolynomial.map (Int.castRingHom (ZMod p))
    have hφ_zero : φ (H₁ * H₂) = 0 := by
      ext α
      simp only [φ, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdvd_H α)
    rw [map_mul] at hφ_zero
    rcases mul_eq_zero.mp hφ_zero with hφ₁ | hφ₂
    · have hdvd_H₁ : ∀ α, (p : ℤ) ∣ H₁.coeff α := by
        intro α
        have h0 := congrArg (fun q : MvPolynomial σ (ZMod p) => q.coeff α) hφ₁
        simp only [φ, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply, Int.coe_castRingHom] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hsucc : r₁ + 1 ≤ gaussVal p G₁ := by
        rw [le_gaussVal_iff p h₁]
        intro α
        rw [hH₁, MvPolynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ (hdvd_H₁ α)
      omega
    · have hdvd_H₂ : ∀ α, (p : ℤ) ∣ H₂.coeff α := by
        intro α
        have h0 := congrArg (fun q : MvPolynomial σ (ZMod p) => q.coeff α) hφ₂
        simp only [φ, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply, Int.coe_castRingHom] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hsucc : r₂ + 1 ≤ gaussVal p G₂ := by
        rw [le_gaussVal_iff p h₂]
        intro α
        rw [hH₂, MvPolynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ (hdvd_H₂ α)
      omega
  omega

/-- Gauss valuation of a constant multiple `C c * G` (`c ≠ 0`, `G ≠ 0`). -/
theorem gaussVal_C_mul {σ : Type*} {c : ℤ} {G : MvPolynomial σ ℤ}
    (hc : c ≠ 0) (hG : G ≠ 0) :
    gaussVal p (MvPolynomial.C c * G) = padicValInt p c + gaussVal p G := by
  classical
  have hC : (MvPolynomial.C c : MvPolynomial σ ℤ) ≠ 0 := by
    intro h
    apply hc
    have h0 := congrArg (fun q : MvPolynomial σ ℤ => q.coeff 0) h
    simp only [MvPolynomial.coeff_C, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h0
    exact h0
  rw [gauss_valuation_additive p hC hG]
  congr 1
  have h_le : ∀ r, r ≤ gaussVal p (MvPolynomial.C c : MvPolynomial σ ℤ) ↔ r ≤ padicValInt p c := by
    intro r
    rw [le_gaussVal_iff p hC]
    constructor
    · intro h
      have h0 := h 0
      rw [MvPolynomial.coeff_C] at h0
      simp only [ite_true] at h0
      rcases (padicValInt_dvd_iff (p := p) r c).mp h0 with h0' | hle
      · exact absurd h0' hc
      · exact hle
    · intro h α
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact (padicValInt_dvd_iff (p := p) r c).mpr (Or.inr h)
      · exact dvd_zero _
  exact le_antisymm ((h_le _).mp le_rfl) ((h_le _).mpr le_rfl)

end GaussValuation

section LocalEvaluationDepth

variable (p : ℕ) [hp : Fact p.Prime] {D : ℕ}

/-- Algebra homomorphism sending `F(Z)` to `F(x + p^ℓ Z)`. -/
noncomputable def shiftScale (x : Fin D → ℤ) (l : ℕ) :
    MvPolynomial (Fin D) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (x i) + MvPolynomial.C ((p : ℤ) ^ l) * MvPolynomial.X i)

/-- Variable-scaling algebra homomorphism sending `X i ↦ C c * X i`. -/
noncomputable def scaleVars (c : ℤ) :
    MvPolynomial (Fin D) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i)

/-- Translation algebra homomorphism sending `X i ↦ C (y i) + X i`. -/
noncomputable def translateVars (y : Fin D → ℤ) :
    MvPolynomial (Fin D) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (y i) + MvPolynomial.X i)

/-- Total degree `|α| = ∑_i α_i` of a multi-index `α : Fin D →₀ ℕ`. -/
def multiDeg (α : Fin D →₀ ℕ) : ℕ :=
  α.sum (fun _ n => n)

theorem scaleVars_coeff (c : ℤ) (G : MvPolynomial (Fin D) ℤ) (α : Fin D →₀ ℕ) :
    (scaleVars c G).coeff α = c ^ (multiDeg α) * G.coeff α := by
  induction G using MvPolynomial.induction_on' with
  | monomial β r =>
    have hmon :
        scaleVars c (MvPolynomial.monomial β r) =
          MvPolynomial.monomial β (c ^ multiDeg β * r) := by
      unfold scaleVars multiDeg
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
      have hprod : β.prod (fun _ n => c ^ n) = c ^ β.sum (fun _ n => n) := by
        unfold Finsupp.prod Finsupp.sum
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hprod, MvPolynomial.monomial_eq, map_mul]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · ring
  | add G₁ G₂ ih₁ ih₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]
    ring

omit hp in
theorem shiftScale_eq_scaleVars_comp (x : Fin D → ℤ) (l : ℕ) (F : MvPolynomial (Fin D) ℤ) :
    shiftScale p x l F = scaleVars ((p : ℤ) ^ l) (shiftScale p x 0 F) := by
  have hcomp :
      (scaleVars ((p : ℤ) ^ l)).comp (shiftScale p x 0) = shiftScale p x l := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scaleVars, shiftScale]
  exact (congrFun (congrArg DFunLike.coe hcomp) F).symm

omit hp in
theorem shiftScale_coeff_eq (x : Fin D → ℤ) (l : ℕ) (F : MvPolynomial (Fin D) ℤ)
    (α : Fin D →₀ ℕ) :
    (shiftScale p x l F).coeff α =
      (p : ℤ) ^ (l * multiDeg α) * (shiftScale p x 0 F).coeff α := by
  rw [shiftScale_eq_scaleVars_comp, scaleVars_coeff, ← pow_mul]

private lemma aeval_int_eq_eval (y : Fin D → ℤ) (G : MvPolynomial (Fin D) ℤ) :
    MvPolynomial.aeval y G = MvPolynomial.eval y G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp
  | mul_X p i hp => simp

omit hp in
theorem shiftScale_coeff_zero (x : Fin D → ℤ) (l : ℕ) (F : MvPolynomial (Fin D) ℤ) :
    (shiftScale p x l F).coeff 0 = MvPolynomial.eval x F := by
  have hcomp :
      (MvPolynomial.aeval (R := ℤ) (0 : Fin D → ℤ)).comp (shiftScale p x l) =
        MvPolynomial.aeval (R := ℤ) x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftScale]
  have heval0 : MvPolynomial.aeval (R := ℤ) (0 : Fin D → ℤ) (shiftScale p x l F) =
      (shiftScale p x l F).coeff 0 := by
    rw [aeval_int_eq_eval, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hevalx : MvPolynomial.aeval (R := ℤ) x F = MvPolynomial.eval x F :=
    aeval_int_eq_eval x F
  rw [← heval0, ← hevalx]
  exact congrFun (congrArg DFunLike.coe hcomp) F

omit hp in
theorem shiftScale_ne_zero_of_eval_ne_zero (x : Fin D → ℤ) (l : ℕ)
    {F : MvPolynomial (Fin D) ℤ} (hFx : MvPolynomial.eval x F ≠ 0) :
    shiftScale p x l F ≠ 0 := by
  intro h0
  apply hFx
  rw [← shiftScale_coeff_zero p x l F, h0]
  simp

omit hp in
theorem translateVars_comp_shiftScale (x y : Fin D → ℤ) (l : ℕ)
    (F : MvPolynomial (Fin D) ℤ) :
    shiftScale p (fun i => x i + (p : ℤ) ^ l * y i) l F =
      translateVars y (shiftScale p x l F) := by
  have hcomp :
      (translateVars y).comp (shiftScale p x l) =
        shiftScale p (fun i => x i + (p : ℤ) ^ l * y i) l := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, shiftScale, translateVars, MvPolynomial.aeval_X,
      map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    ring
  exact (congrFun (congrArg DFunLike.coe hcomp) F).symm

theorem translateVars_neg_cancel (y : Fin D → ℤ) (G : MvPolynomial (Fin D) ℤ) :
    translateVars (fun i => -y i) (translateVars y G) = G := by
  have hcomp :
      (translateVars (fun i => -y i)).comp (translateVars y) =
        AlgHom.id ℤ (MvPolynomial (Fin D) ℤ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, translateVars, MvPolynomial.aeval_X, map_add,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply, map_neg]
    ring
  exact congrFun (congrArg DFunLike.coe hcomp) G

/-- Local Gauss valuation `r_p(F; x, ℓ) = gaussVal p (F(x + p^ℓ Z))` (Appendix B). -/
noncomputable def localGaussVal (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) (l : ℕ) : ℕ :=
  gaussVal p (shiftScale p x l F)

/-- Lemma B.1(i), invariance mod `p^ℓ`: if `x' ≡ x (mod p^ℓ)` coordinatewise, then
`r_p(F; x', ℓ) = r_p(F; x, ℓ)`. -/
theorem localGaussVal_congr_mod (F : MvPolynomial (Fin D) ℤ) (x x' : Fin D → ℤ) (l : ℕ)
    (hFx : MvPolynomial.eval x F ≠ 0) (hFx' : MvPolynomial.eval x' F ≠ 0)
    (hmod : ∀ i : Fin D, (p : ℤ) ^ l ∣ x' i - x i) :
    localGaussVal p F x' l = localGaussVal p F x l := by
  choose y hy using hmod
  have hx' : x' = fun i => x i + (p : ℤ) ^ l * y i := by
    funext i
    linarith [hy i]
  have hne := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
  have hne' := shiftScale_ne_zero_of_eval_ne_zero p x' l hFx'
  unfold localGaussVal
  set r := gaussVal p (shiftScale p x l F)
  set r' := gaussVal p (shiftScale p x' l F)
  have hshift : shiftScale p x' l F = translateVars y (shiftScale p x l F) := by
    rw [hx', translateVars_comp_shiftScale]
  have hle1 : r ≤ r' := by
    rw [le_gaussVal_iff p hne']
    rcases exists_C_pow_mul_of_dvd_coeff p (shiftScale p x l F) r
      ((le_gaussVal_iff p hne r).mp le_rfl) with ⟨H, hH⟩
    intro α
    rw [hshift, hH, map_mul]
    have hC : translateVars y (MvPolynomial.C ((p : ℤ) ^ r)) = MvPolynomial.C ((p : ℤ) ^ r) := by
      simp [translateVars]
    rw [hC, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have hle2 : r' ≤ r := by
    rw [le_gaussVal_iff p hne]
    rcases exists_C_pow_mul_of_dvd_coeff p (shiftScale p x' l F) r'
      ((le_gaussVal_iff p hne' r').mp le_rfl) with ⟨H, hH⟩
    have hback : shiftScale p x l F = translateVars (fun i => -y i) (shiftScale p x' l F) := by
      rw [hshift, translateVars_neg_cancel]
    intro α
    rw [hback, hH, map_mul]
    have hC :
        translateVars (fun i => -y i) (MvPolynomial.C ((p : ℤ) ^ r')) =
          MvPolynomial.C ((p : ℤ) ^ r') := by
      simp [translateVars]
    rw [hC, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  exact le_antisymm hle2 hle1

/-- Lemma B.1(i), upper bound: `r_p(F; x, ℓ) ≤ v_p(F(x))`. -/
theorem localGaussVal_le_eval (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) (l : ℕ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localGaussVal p F x l ≤ padicValInt p (MvPolynomial.eval x F) := by
  have hne := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
  have hdvd : (p : ℤ) ^ localGaussVal p F x l ∣ (shiftScale p x l F).coeff 0 :=
    (le_gaussVal_iff p hne _).mp le_rfl 0
  rw [shiftScale_coeff_zero] at hdvd
  rcases (padicValInt_dvd_iff (p := p) (localGaussVal p F x l) (MvPolynomial.eval x F)).mp hdvd
      with h0 | hle
  · exact absurd h0 hFx
  · exact hle

/-- Lemma B.1(i), monotonicity: `ℓ₁ ≤ ℓ₂ → r_p(F; x, ℓ₁) ≤ r_p(F; x, ℓ₂)`. -/
theorem localGaussVal_mono (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) {l₁ l₂ : ℕ}
    (hFx : MvPolynomial.eval x F ≠ 0) (hle : l₁ ≤ l₂) :
    localGaussVal p F x l₁ ≤ localGaussVal p F x l₂ := by
  have hne₁ := shiftScale_ne_zero_of_eval_ne_zero p x l₁ hFx
  have hne₂ := shiftScale_ne_zero_of_eval_ne_zero p x l₂ hFx
  unfold localGaussVal
  rw [le_gaussVal_iff p hne₂]
  intro α
  have h1 := (le_gaussVal_iff p hne₁ _).mp le_rfl α
  rw [shiftScale_coeff_eq] at h1 ⊢
  have hexp : l₁ * multiDeg α ≤ l₂ * multiDeg α := Nat.mul_le_mul_right _ hle
  have hpow : (p : ℤ) ^ (l₁ * multiDeg α) ∣ (p : ℤ) ^ (l₂ * multiDeg α) :=
    pow_dvd_pow (p : ℤ) hexp
  exact dvd_trans h1 (mul_dvd_mul_right hpow _)

/-- Stabilization of `r_p(F; x, ℓ)` at `ℓ = v_p(F(x))`. -/
theorem localGaussVal_stabilizes_at_eval (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localGaussVal p F x (padicValInt p (MvPolynomial.eval x F)) =
      padicValInt p (MvPolynomial.eval x F) := by
  set v := padicValInt p (MvPolynomial.eval x F)
  refine le_antisymm (localGaussVal_le_eval p F x v hFx) ?_
  have hne := shiftScale_ne_zero_of_eval_ne_zero p x v hFx
  unfold localGaussVal
  rw [le_gaussVal_iff p hne]
  intro α
  by_cases hα : α = 0
  · subst hα
    rw [shiftScale_coeff_zero]
    exact (padicValInt_dvd_iff (p := p) v (MvPolynomial.eval x F)).mpr (Or.inr le_rfl)
  · rw [shiftScale_coeff_eq]
    have hpos : 1 ≤ multiDeg α := by
      have hne_supp : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
      rcases hne_supp with ⟨i, hi⟩
      have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle_sum : α i ≤ α.sum (fun _ n => n) :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
      exact le_trans hi_pos hle_sum
    have hv_le : v ≤ v * multiDeg α := Nat.le_mul_of_pos_right v (by omega)
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hv_le) _

/-- The last depth of change `a_p(F, x)`: the least `ℓ ≥ 0` such that
`r_p(F; x, ℓ) = v_p(F(x))` (Appendix B, Lemma B.1). -/
noncomputable def localEvalDepth (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) : ℕ :=
  open Classical in
  Nat.find (p := fun l => localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩

theorem localEvalDepth_spec (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localGaussVal p F x (localEvalDepth p F x hFx) = padicValInt p (MvPolynomial.eval x F) := by
  classical
  exact Nat.find_spec
    (p := fun l => localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩

theorem localEvalDepth_min' (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ}
    (hl : localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F)) :
    localEvalDepth p F x hFx ≤ l := by
  classical
  exact Nat.find_min'
    (p := fun m => localGaussVal p F x m = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩ hl

theorem localEvalDepth_min (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ} (hl : l < localEvalDepth p F x hFx) :
    localGaussVal p F x l ≠ padicValInt p (MvPolynomial.eval x F) := by
  classical
  exact Nat.find_min
    (p := fun m => localGaussVal p F x m = padicValInt p (MvPolynomial.eval x F))
    ⟨padicValInt p (MvPolynomial.eval x F), localGaussVal_stabilizes_at_eval p F x hFx⟩ hl

/-- Lemma B.1(ii): `a_p(F, x) ≤ v_p(F(x))`. -/
theorem localEvalDepth_le_eval (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) :
    localEvalDepth p F x hFx ≤ padicValInt p (MvPolynomial.eval x F) :=
  localEvalDepth_min' p F x hFx (localGaussVal_stabilizes_at_eval p F x hFx)

/-- Lemma B.1(i): `r_p(F; x, ℓ) = v_p(F(x))` for all `ℓ ≥ a_p(F, x)`. -/
theorem localGaussVal_eq_eval_of_depth_le (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ} (hl : localEvalDepth p F x hFx ≤ l) :
    localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F) :=
  le_antisymm (localGaussVal_le_eval p F x l hFx)
    (localEvalDepth_spec p F x hFx ▸ localGaussVal_mono p F x hFx hl)

/-- Lemma B.1(i): strict increase `r_p(F; x, ℓ) < r_p(F; x, ℓ + 1)` for all `ℓ < a_p(F, x)`. -/
theorem localGaussVal_strictMono_lt_depth (F : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (hFx : MvPolynomial.eval x F ≠ 0) {l : ℕ} (hl : l < localEvalDepth p F x hFx) :
    localGaussVal p F x l < localGaussVal p F x (l + 1) := by
  have hne_eq := localEvalDepth_min p F x hFx hl
  have hlt_eval : gaussVal p (shiftScale p x l F) < padicValInt p (MvPolynomial.eval x F) :=
    lt_of_le_of_ne (localGaussVal_le_eval p F x l hFx) hne_eq
  have hne_l := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
  have hne_l1 := shiftScale_ne_zero_of_eval_ne_zero p x (l + 1) hFx
  suffices hsucc : localGaussVal p F x l + 1 ≤ localGaussVal p F x (l + 1) by omega
  unfold localGaussVal
  rw [le_gaussVal_iff p hne_l1]
  intro α
  by_cases hα : α = 0
  · subst hα
    rw [shiftScale_coeff_zero]
    exact (padicValInt_dvd_iff (p := p) (gaussVal p (shiftScale p x l F) + 1)
      (MvPolynomial.eval x F)).mpr (Or.inr (by omega))
  · have hpos : 1 ≤ multiDeg α := by
      have hne_supp : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
      rcases hne_supp with ⟨i, hi⟩
      have hi_pos : 1 ≤ α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle_sum : α i ≤ α.sum (fun _ n => n) :=
        Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
      exact le_trans hi_pos hle_sum
    have h1 := (le_gaussVal_iff p hne_l _).mp le_rfl α
    rw [shiftScale_coeff_eq] at h1 ⊢
    have hexp : (l + 1) * multiDeg α = (l * multiDeg α) + multiDeg α := by ring
    rw [hexp, pow_succ, pow_add]
    have hstep :
        (p : ℤ) ^ (gaussVal p (shiftScale p x l F)) * (p : ℤ) ^ 1 ∣
          ((p : ℤ) ^ (l * multiDeg α) * (shiftScale p x 0 F).coeff α) * (p : ℤ) ^ multiDeg α :=
      mul_dvd_mul h1 (pow_dvd_pow (p : ℤ) hpos)
    have hrew :
        (p : ℤ) ^ (l * multiDeg α) * (p : ℤ) ^ multiDeg α * (shiftScale p x 0 F).coeff α =
          ((p : ℤ) ^ (l * multiDeg α) * (shiftScale p x 0 F).coeff α) * (p : ℤ) ^ multiDeg α := by
      ring
    rw [hrew]
    simpa [pow_one] using hstep

/-- Lemma B.1(ii): scaling invariance `a_p(c F, x) = a_p(F, x)` for every nonzero `c ∈ ℤ`. -/
theorem localEvalDepth_const_mul (c : ℤ) (hc : c ≠ 0) (F : MvPolynomial (Fin D) ℤ)
    (x : Fin D → ℤ) (hFx : MvPolynomial.eval x F ≠ 0) :
    localEvalDepth p (MvPolynomial.C c * F) x (by simp [hc, hFx]) =
      localEvalDepth p F x hFx := by
  have hcFx : MvPolynomial.eval x (MvPolynomial.C c * F) ≠ 0 := by simp [hc, hFx]
  have hEq :
      ∀ l : ℕ,
        localGaussVal p (MvPolynomial.C c * F) x l =
          padicValInt p (MvPolynomial.eval x (MvPolynomial.C c * F)) ↔
        localGaussVal p F x l = padicValInt p (MvPolynomial.eval x F) := by
    intro l
    have hne := shiftScale_ne_zero_of_eval_ne_zero p x l hFx
    have hshift : shiftScale p x l (MvPolynomial.C c * F) = MvPolynomial.C c * shiftScale p x l F := by
      rw [map_mul]
      simp [shiftScale]
    have hgv : localGaussVal p (MvPolynomial.C c * F) x l =
        padicValInt p c + localGaussVal p F x l := by
      unfold localGaussVal
      rw [hshift, gaussVal_C_mul p hc hne]
    have hev : padicValInt p (MvPolynomial.eval x (MvPolynomial.C c * F)) =
        padicValInt p c + padicValInt p (MvPolynomial.eval x F) := by
      rw [map_mul, MvPolynomial.eval_C, padicValInt.mul hc hFx]
    rw [hgv, hev]
    omega
  refine le_antisymm ?_ ?_
  · exact localEvalDepth_min' p (MvPolynomial.C c * F) x hcFx
      ((hEq _).mpr (localEvalDepth_spec p F x hFx))
  · exact localEvalDepth_min' p F x hFx
      ((hEq _).mp (localEvalDepth_spec p (MvPolynomial.C c * F) x hcFx))

/-- Lemma B.1(iii): additivity of `r_p` on products,
`r_p(F₁ F₂; x, ℓ) = r_p(F₁; x, ℓ) + r_p(F₂; x, ℓ)`. -/
theorem localGaussVal_mul (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ) (l : ℕ)
    (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0) :
    localGaussVal p (F₁ * F₂) x l = localGaussVal p F₁ x l + localGaussVal p F₂ x l := by
  unfold localGaussVal
  rw [map_mul]
  exact gauss_valuation_additive p
    (shiftScale_ne_zero_of_eval_ne_zero p x l h₁)
    (shiftScale_ne_zero_of_eval_ne_zero p x l h₂)

/-- Lemma B.1(iii): product depth identity `a_p(F₁ F₂, x) = max (a_p(F₁, x)) (a_p(F₂, x))`. -/
theorem localEvalDepth_mul (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0) :
    localEvalDepth p (F₁ * F₂) x (by simp [h₁, h₂]) =
      max (localEvalDepth p F₁ x h₁) (localEvalDepth p F₂ x h₂) := by
  have h12 : MvPolynomial.eval x (F₁ * F₂) ≠ 0 := by simp [h₁, h₂]
  have hiff :
      ∀ l : ℕ,
        localGaussVal p (F₁ * F₂) x l = padicValInt p (MvPolynomial.eval x (F₁ * F₂)) ↔
        localGaussVal p F₁ x l = padicValInt p (MvPolynomial.eval x F₁) ∧
          localGaussVal p F₂ x l = padicValInt p (MvPolynomial.eval x F₂) := by
    intro l
    rw [localGaussVal_mul p F₁ F₂ x l h₁ h₂, map_mul, padicValInt.mul h₁ h₂]
    have hle1 := localGaussVal_le_eval p F₁ x l h₁
    have hle2 := localGaussVal_le_eval p F₂ x l h₂
    omega
  refine le_antisymm ?_ ?_
  · refine localEvalDepth_min' p (F₁ * F₂) x h12 ((hiff _).mpr ⟨?_, ?_⟩)
    · exact localGaussVal_eq_eval_of_depth_le p F₁ x h₁ (le_max_left _ _)
    · exact localGaussVal_eq_eval_of_depth_le p F₂ x h₂ (le_max_right _ _)
  · have hspec := (hiff (localEvalDepth p (F₁ * F₂) x h12)).mp
      (localEvalDepth_spec p (F₁ * F₂) x h12)
    exact max_le (localEvalDepth_min' p F₁ x h₁ hspec.1) (localEvalDepth_min' p F₂ x h₂ hspec.2)

/-- Bundled statement of Appendix B, Lemma B.1 (`local_eval_depth_properties`). -/
theorem local_eval_depth_properties (F₁ F₂ : MvPolynomial (Fin D) ℤ) (x : Fin D → ℤ)
    (h₁ : MvPolynomial.eval x F₁ ≠ 0) (h₂ : MvPolynomial.eval x F₂ ≠ 0) :
    (∀ l₁ l₂, l₁ ≤ l₂ → localGaussVal p F₁ x l₁ ≤ localGaussVal p F₁ x l₂) ∧
    (∀ l, l < localEvalDepth p F₁ x h₁ → localGaussVal p F₁ x l < localGaussVal p F₁ x (l + 1)) ∧
    (∀ l, localEvalDepth p F₁ x h₁ ≤ l →
      localGaussVal p F₁ x l = padicValInt p (MvPolynomial.eval x F₁)) ∧
    localEvalDepth p F₁ x h₁ ≤ padicValInt p (MvPolynomial.eval x F₁) ∧
    (∀ l, localGaussVal p (F₁ * F₂) x l = localGaussVal p F₁ x l + localGaussVal p F₂ x l) ∧
    localEvalDepth p (F₁ * F₂) x (by simp [h₁, h₂]) =
      max (localEvalDepth p F₁ x h₁) (localEvalDepth p F₂ x h₂) :=
  ⟨fun _ _ hle => localGaussVal_mono p F₁ x h₁ hle,
   fun _ hl => localGaussVal_strictMono_lt_depth p F₁ x h₁ hl,
   fun _ hl => localGaussVal_eq_eval_of_depth_le p F₁ x h₁ hl,
   localEvalDepth_le_eval p F₁ x h₁,
   fun l => localGaussVal_mul p F₁ F₂ x l h₁ h₂,
   localEvalDepth_mul p F₁ F₂ x h₁ h₂⟩

end LocalEvaluationDepth

end EllipticCurvesByConductor
