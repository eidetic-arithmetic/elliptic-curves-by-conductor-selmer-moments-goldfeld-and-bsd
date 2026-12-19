module
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Euler's identity in Section 7, and numerical deductions for the enlarged group. -/
@[expose] public section
namespace EllipticCurvesByConductor
open Real
noncomputable section

/-- Euler's product identity for every 0 ≤ q < 1. Both products are
    convergent and nonzero, as seen from their logarithms. -/
theorem reciprocal_product_eq_odd {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) :
    (∏' n : ℕ, (1 + q^(n+1))⁻¹) = ∏' n : ℕ, (1 - q^(2*n+1)) := by
  let f (n : ℕ) := 1 - q^(n+1)
  let g (n : ℕ) := 1 + q^(n+1)
  have hs : Summable (fun n : ℕ => q^(n+1)) :=
    (summable_geometric_of_lt_one hq h1).comp_injective (fun ⦃a b⦄ h => by omega)
  have hf : Summable (fun n => Real.log (f n)) := by
    simpa only [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  have hg : Summable (fun n => Real.log (g n)) :=
    Real.summable_log_one_add_of_summable hs
  have hfp : ∀ n, 0 < f n := fun n =>
    sub_pos.mpr (pow_lt_one₀ hq h1 (Nat.succ_ne_zero n))
  have hgp : ∀ n, 0 < g n := fun n => by unfold g; positivity
  have em : Multipliable (fun n => f (2*n)) :=
    Real.multipliable_of_summable_log (fun n => hfp _) (hf.comp_injective (by
      intro a b h; omega))
  have om : Multipliable (fun n => f (2*n+1)) :=
    Real.multipliable_of_summable_log (fun n => hfp _) (hf.comp_injective (by
      intro a b h
      change 2*a+1 = 2*b+1 at h
      omega))
  have nz : (∏' n, f n) ≠ 0 :=
    (Real.rexp_tsum_eq_tprod hfp hf) ▸ (Real.exp_pos _).ne'
  have ng : (∏' n, g n) ≠ 0 :=
    (Real.rexp_tsum_eq_tprod hgp hg) ▸ (Real.exp_pos _).ne'
  have fm := Real.multipliable_of_summable_log hfp hf
  have gm := Real.multipliable_of_summable_log hgp hg
  have sq : ∀ n, f n * g n = f (2*n+1) := by
    intro n
    unfold f g
    rw [show 2*n+1+1 = (n+1)*2 by omega, pow_mul]
    ring
  have e := tprod_even_mul_odd (f := f) em om
  have d : (∏' n, f (2*n+1)) = (∏' n, f n) * (∏' n, g n) := by
    rw [← fm.tprod_mul gm]
    exact tprod_congr (fun n => (sq n).symm)
  rw [d] at e
  change (∏' n, (g n)⁻¹) = ∏' n, f (2*n)
  rw [gm.tprod_inv₀ ng]
  apply inv_eq_of_mul_eq_one_right
  apply mul_left_cancel₀ nz
  rw [mul_one]
  convert e using 1
  ring

/-- The product identity for the prime-twist constant. -/
theorem prime_twist_product :
    (∏' n : ℕ, (1 + (1/2:ℝ)^(n+1))⁻¹) = ∏' n : ℕ, (1 - (1/2:ℝ)^(2*n+1)) :=
  reciprocal_product_eq_odd (by norm_num) (by norm_num)

/-- The numerical implications for the enlarged set of twisting primes.
    The matching bound is a hypothesis, supplied by the finite check. -/
theorem parity_matching_nineteen (F : ℝ) (hF : (544808672 : ℝ) / 10 ^ 9 ≤ F) :
    21 / 20 - (3 / 10) * F < 887 / 1000 ∧
    837 / 1000 < 19 / 24 + F / 12 ∧
    204 / 1000 < (3 / 8) * F ∧
    258 / 1000 < (19 / 40) * F ∧
    2724 / 10000 < F / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end
end EllipticCurvesByConductor
