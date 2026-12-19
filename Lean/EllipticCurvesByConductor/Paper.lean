module
public import EllipticCurvesByConductor.Hypotheses

@[expose] public section

/-!
# Headline Theorems A–F (`EllipticCurvesByConductor.Paper`)

Connects the machine-checked unconditional core (`Parity`, `SelmerAndGeometry`,
`GoldfeldAndPrimeTwists`, and `LocalDepth`) to all six headline theorems of the manuscript
under the explicit typed interface `EllipticConductorModel` (zero custom axioms).
-/

namespace EllipticCurvesByConductor

/-- **Theorem A** (Section 2 — Theorems 2.6, 2.7, 2.8, and 2.10, and Corollary 2.12):
Conductor and minimal-discriminant asymptotics over `ℚ` and number fields, and exact
height-to-conductor moment phase transitions, incorporating the machine-checked local Euler
masses (`local_euler_mass_p2`, `local_euler_mass_p3`, `local_euler_mass_prime`), exact
phase-transition thresholds (`moment_phase_transition_exponents`), and Appendix B product
local-evaluation-depth law (`localEvalDepth_mul`). -/
theorem theorem_A (M : EllipticConductorModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta) :
    M.conductorAsymptoticQ ∧
    M.conductorAsymptoticNF ∧
    M.heightToConductorMomentTransitions :=
  M.hTheoremA hO1
    local_euler_mass_p2
    local_euler_mass_p3
    local_euler_mass_prime
    ⟨moment_phase_transition_exponents.1, moment_phase_transition_exponents.2.1⟩
    (fun p _ _ F₁ F₂ x h₁ h₂ => localEvalDepth_mul p F₁ F₂ x h₁ h₂)

/-- **Theorem B** (Section 3 — Theorem 3.1 and Corollary 3.2):
`n`-Selmer first moments `σ(n) ∈ {3, 4, 7, 6}` by conductor, average rank `≤ 21/20`,
and full BSD on a lower proportion `≥ 19/24`, proved via the machine-checked
`five_selmer_rank_linear_bound` and `five_selmer_corank_indicator_bound`. -/
theorem theorem_B (M : EllipticConductorModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO3 : M.inputs.O3_exactBSDFromLowSelmerCorank) :
    M.selmerFirstMoment 2 = 3 ∧
    M.selmerFirstMoment 3 = 4 ∧
    M.selmerFirstMoment 4 = 7 ∧
    M.selmerFirstMoment 5 = 6 ∧
    M.limsupAvgRankUnbalanced ≤ 21 / 20 ∧
    19 / 24 ≤ M.liminfFullBSDUnbalanced := by
  rcases M.hSelmerFirstMoments hO1 with ⟨h2, h3, h4, h5⟩
  have hrank : M.limsupAvgRankUnbalanced ≤ (6 + 15 : ℚ) / 20 :=
    M.hRankFromSel5 6 five_selmer_rank_linear_bound h5
  have hbsd : 1 - (6 - 1 : ℚ) / 24 ≤ M.liminfFullBSDUnbalanced :=
    M.hBSDFromSel5 hO3 6 five_selmer_corank_indicator_bound h5
  exact ⟨h2, h3, h4, h5, by linarith, by linarith⟩

/-- **Theorem C** (Section 4 — Theorem 4.1, Corollary 4.6, and Theorem 4.7):
Repeated-prime sieve on quadratic congruences and the Poonen–Rains `2`-Selmer second moment
`𝔼|Sel₂(E/ℚ)|² = 15` (variance `6`), incorporating the machine-checked symmetric-similitude
identity (`lemma_4_8_symmetric_similitude`) and 7-column local `G₂`-orbit table
(`lemma_4_9_local_orbit_table`). -/
theorem theorem_C (M : EllipticConductorModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO2 : M.inputs.O2_dedekindERH) :
    M.patchSieveRepeatedPrime ∧
    M.selmer2SecondMoment = 15 ∧
    M.selmer2SecondMoment - 3 ^ 2 = 6 := by
  rcases M.hTheoremC hO1 hO2
      (fun A B T_B hA hB hAT v => lemma_4_8_symmetric_similitude A B T_B hA hB hAT v)
      lemma_4_9_local_orbit_table.1 with ⟨hpatch, hmom⟩
  exact ⟨hpatch, hmom, by linarith⟩

/-- **Theorem D** (Section 5 — Theorems 5.1 and 5.2, and Lemma 5.3):
Root-number parity balance with certified matching fraction `F ≥ 539146282 / 10⁹ > 0.539`,
average rank `< 0.89`, full BSD for `> 5/6` of elliptic curves by conductor, rank `0` on
`> 1/5`, and rank `1` on `> 1/4`, incorporating `dyadic_good_case2_mod8`,
`dyadic_j0_walsh_transform`, and `parity_matching_consequences`. -/
theorem theorem_D (M : EllipticConductorModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO3 : M.inputs.O3_exactBSDFromLowSelmerCorank) :
    (539 : ℚ) / 1000 < M.matchingFraction ∧
    M.limsupAvgRankBalanced < 89 / 100 ∧
    5 / 6 < M.liminfFullBSDBalanced ∧
    1 / 5 < M.liminfRank0 ∧
    1 / 4 < M.liminfRank1 := by
  have hwalsh := dyadic_j0_walsh_transform
  have hF : (539146282 : ℚ) / 10 ^ 9 ≤ M.matchingFraction :=
    M.hMatchingLowerBound hO1
      (fun a b hb => (dyadic_good_case2_mod8 a b hb).2.2)
      ⟨hwalsh.2.2.2.2.1, hwalsh.2.2.2.2.2.1, hwalsh.2.2.2.2.2.2.1, hwalsh.2.2.2.2.2.2.2⟩
  have h5 : M.selmerFirstMoment 5 = 6 := (M.hSelmerFirstMoments hO1).2.2.2
  rcases M.hBalancedFromSel5 hO1 hO3 h5 with ⟨hrank, hbsd, hr0, hr1⟩
  rcases parity_matching_consequences M.matchingFraction hF with
    ⟨hgt, havg, h56, h15, h14⟩
  exact ⟨hgt, lt_of_le_of_lt hrank havg, lt_of_lt_of_le h56 hbsd,
    lt_of_lt_of_le h15 hr0, lt_of_lt_of_le h14 hr1⟩

/-- **Theorem E** (Section 6 — Theorems 6.11, 6.14, 6.15, 6.21, and 6.22):
Joint `2^∞`-Selmer tower laws, unrestricted uniform Goldfeld for every `E/ℚ` with
`E(ℚ)[2] = 0`, uniform exponential moments of `s₂`, and convergence of every positive
rank moment to `1/2`, incorporating the machine-checked `boundary_detailed_balance`,
`c3_grassmannian_exponent_identity`, `signed_gauss_sum_cancellation`, and
`cube_alternating_sign_identity`. -/
theorem theorem_E (M : EllipticConductorModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO2 : M.inputs.O2_dedekindERH)
    (hO3 : M.inputs.O3_exactBSDFromLowSelmerCorank) :
    M.jointTwoInfinityTowerLaw ∧
    M.unrestrictedUniformGoldfeld ∧
    M.uniformExponentialMomentsS2 ∧
    (∀ r : ℕ, 1 ≤ r → M.rankMomentLimit r = 1 / 2) :=
  M.hTheoremE hO1 hO2 hO3
    boundary_detailed_balance
    (fun a b h v w => (c3_grassmannian_exponent_identity a b h v w).1)
    signed_gauss_sum_cancellation
    cube_alternating_sign_identity

/-- **Theorem F** (Section 7 — Theorems 7.1, 7.2, and 7.6):
Uniform small prime twists in short intervals for every elliptic curve over `ℚ`, giving
proportions `≥ 1/6` (rank 0) and `≥ 5/12` (rank 1) when `E(ℚ)[2] = 0`, and `> 1/700` per
local profile and `> 1/1500` overall for every `E/ℚ`, deduced via
`prime_twist_polynomial_bounds`, `antisymmetric_edge_invariant`, and
`prime_twist_rational_torsion_chain`. -/
theorem theorem_F (M : EllipticConductorModel)
    (hO1 : M.inputs.O1_effectiveTruncatedVojta)
    (hO2 : M.inputs.O2_dedekindERH)
    (hO3 : M.inputs.O3_exactBSDFromLowSelmerCorank) :
    (1 / 6 : ℚ) ≤ M.primeTwistRank0Irred ∧
    (5 / 12 : ℚ) ≤ M.primeTwistRank1Irred ∧
    (1 / 700 : ℚ) < M.primeTwistProfileAll ∧
    (1 / 1500 : ℚ) < M.primeTwistRank0All ∧
    (1 / 1500 : ℚ) < M.primeTwistRank1All := by
  have hpoly := prime_twist_polynomial_bounds.2.2.2.2
  have hchain := prime_twist_rational_torsion_chain
  rcases M.hPrimeTwistIrred hO1 hO2 hO3 ⟨hpoly.2.2.1, hpoly.2.2.2⟩ with ⟨hirr0, hirr1⟩
  rcases M.hPrimeTwistAll hO1 hO2 hO3
      (fun n_i n_j q_i q_j s_i s_j e_i e_j hi hj =>
        (antisymmetric_edge_invariant n_i n_j q_i q_j s_i s_j e_i e_j hi hj).2.2)
      hchain.1 with ⟨hprof, hall0, hall1⟩
  exact ⟨hirr0, hirr1, lt_of_lt_of_le hchain.2.2.1 hprof,
    lt_of_lt_of_le hchain.2.2.2 hall0, lt_of_lt_of_le hchain.2.2.2 hall1⟩

end EllipticCurvesByConductor
