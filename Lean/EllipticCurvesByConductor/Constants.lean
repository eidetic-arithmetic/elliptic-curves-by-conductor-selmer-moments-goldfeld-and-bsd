module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The beta integral in the sign law of Section 5. -/
@[expose] public section
namespace EllipticCurvesByConductor
open Real
noncomputable section

/-- The real beta function on positive arguments, evaluated through Gamma. -/
def betaValue (s t : ℝ) := Gamma s * Gamma t / Gamma (s+t)

/-- Agreement with the Euler beta integral. -/
theorem beta_integral_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Complex.betaIntegral s t = (betaValue s t : ℂ) := by
  have e := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s : ℂ)) (t := (t : ℂ))
    (by simpa using hs) (by simpa using ht)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at e
  have hn : (Gamma (s+t) : ℂ) ≠ 0 := by
    exact_mod_cast (Gamma_pos_of_pos (add_pos hs ht)).ne'
  unfold betaValue
  rw [Complex.ofReal_div, Complex.ofReal_mul, eq_div_iff hn, e, mul_comm]

/-- Beta ratio in the sign law for the real discriminant. The reduction of
    the volumes to beta integrals is in the manuscript. -/
theorem archimedean_beta_ratio :
    (betaValue (1/2) (1/3) + betaValue (1/3) (1/6)) / betaValue (1/2) (1/6) =
      Real.sqrt 3 := by
  have h1 := Gamma_mul_Gamma_one_sub (1/6)
  have h2 := Gamma_mul_Gamma_one_sub (1/3)
  have h3 := Gamma_mul_Gamma_one_sub (1/2)
  norm_num [← div_eq_mul_one_div, sin_pi_div_six, sin_pi_div_three, sin_pi_div_two] at h1 h2 h3
  have a : 0 < Gamma (1/6) := Gamma_pos_of_pos (by norm_num)
  have b : 0 < Gamma (1/3) := Gamma_pos_of_pos (by norm_num)
  have c : 0 < Gamma (1/2) := Gamma_pos_of_pos (by norm_num)
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have pos : 0 < Real.sqrt 3 := by positivity
  have d : Gamma (2/3) = (π / (Real.sqrt 3/2)) / Gamma (1/3) :=
    (eq_div_iff b.ne').mpr (by rw [mul_comm]; exact h2)
  have e : Gamma (5/6) = (π / (1/2)) / Gamma (1/6) :=
    (eq_div_iff a.ne').mpr (by rw [mul_comm]; exact h1)
  have gamma_half : Gamma (1/2) ^ 2 = π := by
    rw [pow_two]
    exact h3
  unfold betaValue
  rw [show (1:ℝ)/2+1/3=5/6 by norm_num, show (1:ℝ)/3+1/6=1/2 by norm_num,
    show (1:ℝ)/2+1/6=2/3 by norm_num, e, d]
  field_simp
  ring_nf
  nlinarith [congrArg (fun v : ℝ => v * π) sq]

/-- The same ratio, with each beta value expressed as its integral. -/
theorem archimedean_beta_integral_ratio :
    (Complex.betaIntegral ((1/2:ℝ) : ℂ) ((1/3:ℝ) : ℂ) +
     Complex.betaIntegral ((1/3:ℝ) : ℂ) ((1/6:ℝ) : ℂ)) /
     Complex.betaIntegral ((1/2:ℝ) : ℂ) ((1/6:ℝ) : ℂ) = (Real.sqrt 3 : ℂ) := by
  rw [beta_integral_eq (by norm_num) (by norm_num),
    beta_integral_eq (by norm_num) (by norm_num),
    beta_integral_eq (by norm_num) (by norm_num),
    ← Complex.ofReal_add, ← Complex.ofReal_div, archimedean_beta_ratio]
end
end EllipticCurvesByConductor
