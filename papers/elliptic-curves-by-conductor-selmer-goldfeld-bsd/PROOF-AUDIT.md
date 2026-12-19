# Proof audit: Elliptic Curves by Conductor: Asymptotics, Selmer Moments, Goldfeld's Conjecture, and the Birch–Swinnerton-Dyer Formula

Numbers refer to the compiled paper `Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.pdf` (104 pages).

- **[L]** Checked in Lean 4.36.0 (`Lean/EllipticCurvesByConductor/LocalDepth.lean`, `SelmerAndGeometry.lean`, `Parity.lean`, `GoldfeldAndPrimeTwists.lean`, `Constants.lean`, `Products.lean`, and `Paper.lean` — partial formalization of core algebraic, combinatorial, and local-depth ingredients; full analytic/cohomological theorems remain `[W]`).
- **[C]** Cited external result: OpenAI's three public preprints **(O1)** (*Vojta's conjecture and strong Bombieri–Lang*, December 11, 2026, Theorem A), **(O2)** (*The extended Riemann hypothesis for Dedekind zeta functions*, December 11, 2026), and **(O3)** (*Exact Birch–Swinnerton-Dyer formula from low Selmer corank*, October 7, 2026, Theorem 1.1); together with every classical arithmetic-geometry and number-theory reference cited in the bibliography ([BM], [BS2]–[BS5], [BSS], [BSW], [Cowan], [Deligne], [DD], [Goldfeld], [Halberstadt], [Hironaka1964], [Kenku], [KMR], [KMRM], [LO], [Malle], [Milne], [Morgan], [MS], [NSW], [PR], [Rohrlich], [Silverman], [Smith1]–[Smith3], [Tate], [Vojta1987], [Watkins], and [Wilkie]).
- **[W]** Written in the paper only (including exact integer and rational interval-arithmetic certification described in Appendix C).

## External Inputs

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| **(O1)** Effective Truncated Vojta Inequality (eq. (1)) | [C] | External input: OpenAI, December 11, 2026, Theorem A ([OpenAIVojta2026]). |
| **(O2)** Extended Riemann Hypothesis for Dedekind Zeta Functions | [C] | External input: OpenAI, December 11, 2026 ([OpenAIERH2026]); invoked via Lagarias–Odlyzko effective Chebotarev ([LO]). |
| **(O3)** Exact BSD Formula from Low Selmer Corank | [C] | External input: OpenAI, October 7, 2026, Theorem 1.1 ([OpenAIBSD2026]). |

## Headline Main Theorems (Section 1)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem A (Conductor and minimal-discriminant asymptotics, moment transitions, and number fields) | [W] | Conditional on **(O1)**; summarizes Theorems 2.6, 2.7, 2.8, and 2.10, Corollaries 2.3, 2.9, and 2.12, and Proposition 2.11. |
| Theorem B ($n$-Selmer first moments for $n \in \{2,3,4,5\}$ by conductor over number fields) | [W] | Conditional on **(O1)** (and **(O3)** for the $\ge 19/24$ full BSD conclusion); summarizes Theorem 3.1 and Corollary 3.2. |
| Theorem C (Short polynomial patches and the Poonen–Rains $2$-Selmer second moment) | [W] | Theorem 4.1 conditional on **(O1)** only; Corollary 4.6 and Theorem 4.7 conditional on **(O1)** and **(O2)**; summarizes Theorem 4.1, Corollary 4.6, and Theorem 4.7. |
| Theorem D (Root-number parity balance, average rank $< 0.89$, and $> 5/6$ full BSD by conductor) | [W] | Theorem 5.2 and Theorem 5.1(i) conditional on **(O1)** only (plus exact integer/rational interval arithmetic certified in Appendix C yielding $F \ge 0.539146282 > 0.539$); Theorem 5.1(ii)–(iii) additionally use **(O3)** at $q = 5$. |
| Theorem E (Joint $2^\infty$-Selmer towers and uniform Goldfeld for $E(\mathbb Q)[2]=0$) | [W] | Part (i) conditional on **(O2)** and **(O3)** (tower law uses **(O2)** only); part (ii) conditional on **(O1)**, **(O2)**, and **(O3)**; summarizes Theorems 6.11, 6.14, 6.15, 6.21, and 6.22. |
| Theorem F (Uniform small prime twists in short intervals for every elliptic curve over $\mathbb{Q}$) | [W] | Part (i) ($E(\mathbb{Q})[2] = 0$) conditional on **(O1)**, **(O2)**, and **(O3)**; part (ii) ($E(\mathbb{Q})[2] \ne 0$) conditional on **(O2)** and **(O3)** only; summarizes Theorems 7.1, 7.2, and 7.6. |

## Section 2: Conductor and Minimal Discriminant Asymptotics over $\mathbb{Q}$ and Number Fields

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma 2.1 (Marked-Line Spacing) | [W] | Conditional on **(O1)**; blow-up of $(\mathbb{P}^1)^k$ along triple-mark coincidences and the strict diagonal $\Lambda$. |
| Proposition 2.2 (Conductor-to-Height Tail) | [W] | Conditional on **(O1)**; uses Lemma 2.1, Corollary A.8(i), invisible bad primes, and Dirichlet's unit theorem. |
| Corollary 2.3 (Uniform Conductor Upper Bound) | [W] | Conditional on **(O1)**; uses Proposition 2.2, Corollary A.8(i), and Northcott's theorem. |
| Lemma 2.4 (Local Moments and Bounded Precision at $\mathfrak{p} \mid 6$) | [W] | Unconditional; Hensel lifting, Tate's algorithm, and Tate uniformization ([Silverman]). |
| Lemma 2.5 (Archimedean Volume and Tail) | [W] | Unconditional; weighted homogeneity, Jacobian calculation, and Markov's inequality. |
| Theorem 2.6 (Distributional Conductor and Discriminant Law over $\mathbb{Q}$) | [W] | Conditional on **(O1)**; uses Proposition 2.2, Lemmas 2.4 and 2.5, Theorem B.8, and [Cowan]. |
| Theorem 2.7 (Brumer–McGuinness and Watkins Laws with Power Saving) | [W] | Conditional on **(O1)**; direct specialization of Theorem 2.6. |
| Theorem 2.8 (Uniform Conductor and Discriminant Asymptotic over Number Fields) | [W] | Conditional on **(O1)**; uses Proposition 2.2, Corollary 2.3, Lemmas 2.4 and 2.5, Minkowski's theorems, and Theorem B.8. |
| Corollary 2.9 (Joint Class and Local Distribution over Number Fields) | [W] | Conditional on **(O1)**; follows directly from the proof of Theorem 2.8. |
| Theorem 2.10 (Generic Height-to-Conductor Moments) | [W] | Conditional on **(O1)**; uses Proposition 2.2, Lemma 2.5, and Theorem 2.6. |
| Proposition 2.11 (Moments of Exceptional Twists) | [W] | Unconditional; Möbius inversion and partial summation on $j \in \{0, 1728\}$. |
| Corollary 2.12 (Phase Transitions of Height-to-Conductor Moments) | [W] | Conditional on **(O1)**; combines Theorem 2.10 and Proposition 2.11. Exact phase-transition thresholds $(q_0, q_1) = (1/12, 1/2)$ and $(2/21, 1/3)$ also checked in Lean (`Parity.lean`). |

## Section 3: $n$-Selmer First Moments ($n = 2, 3, 4, 5$) by Conductor over Number Fields

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 3.1 ($n$-Selmer Averages by Height, Discriminant, and Conductor) | [W] | Conditional on **(O1)**; uses Proposition 2.2, Theorem 2.8, Lemmas 3.3–3.5, Corollary A.8(iii), [BS2]–[BS5], [BSW], and [Wilkie]. |
| Corollary 3.2 (Average Rank $\le 21/20$ and $\ge 19/24$ Full BSD) | [W] | Rank bound conditional on **(O1)** (from Theorem 3.1 at $n = 5$); $\ge 19/24$ full BSD additionally uses **(O3)** at $q = 5$. Algebraic inequalities $20r - 15 \le 5^r$ and $|\operatorname{Sel}_5| \ge 1 + 24\mathbf{1}_{|\operatorname{Sel}_5| \ge 25}$ also checked in Lean (`SelmerAndGeometry.lean`). |
| Lemma 3.3 (Extended-Precision Polynomial Sieve) | [W] | Conditional on **(O1)**; derived from Theorems B.7 and B.8. |
| Lemma 3.4 (Finite Transporters and Local Weight Precision) | [W] | Unconditional; finite étale transporter morphism, Nullstellensatz, Hensel's lemma, and Lemma 2.4. |
| Lemma 3.5 (Positive-Density Sieve for Non-Generic Elements and Torsion) | [W] | Unconditional; Lang–Weil, Lang's theorem, Chebotarev's density theorem, and Chebyshev's inequality. |

## Section 4: Short Polynomial Patches and the Poonen–Rains Second Moment

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 4.1 (Repeated-Prime Sieve on Quadratic Congruences) | [W] | Conditional on **(O1)** only; combines Proposition 4.4, Lemma 4.5, and Möbius inversion. |
| Lemma 4.2 (Short Lattice Bases) | [W] | Unconditional; geometry of numbers and Minkowski's second theorem. |
| Lemma 4.3 (Reducedness and Content of the Patch Polynomial) | [W] | Unconditional; unimodular change of basis and polarization of $\Phi$. |
| Proposition 4.4 (Large Repeated-Prime Tail on Quadratic Congruences) | [W] | Conditional on **(O1)**; uses Lemmas 4.2 and 4.3, Theorem B.7, and double counting. |
| Lemma 4.5 (Small-Modulus Comparison on Quadratic Congruences) | [W] | Unconditional; quadratic Gauss sums, o-minimal fiber dimension, and cell subdivision. |
| Corollary 4.6 (The Rank-One Sieve on $\operatorname{Sym}_n$) | [W] | Conditional on **(O1)** and **(O2)**; specializes Theorem 4.1 and Proposition 4.4 to $\Phi(r) = rr^{\mathsf{t}}$ using small squareclass representatives via **(O2)**. |
| Theorem 4.7 (Poonen–Rains $2$-Selmer Second Moment) | [W] | Conditional on **(O1)** and **(O2)**; uses Proposition 2.2, Theorem 3.1, Lemma 3.3, Corollary 4.6, Lemmas 4.8–4.13, Corollary A.8(iii), and [BSS]. |
| Lemma 4.8 (Nondistinguished Orbits via Totally Isotropic Planes) | [W] | Unconditional; trace duality and Galois cohomology ([BSS]). |
| Lemma 4.9 (Unit Local Masses at Large Primes) | [W] | Unconditional; maximal order in $K_g$, $R$-module structure, and seven-column local orbit enumeration ([BS2], [BSS]); seven-column orbit table also checked in `scripts/verify_all.py` and Lean (`SelmerAndGeometry.lean`). |
| Lemma 4.10 (Precision of Local Weights for $G_1$ and $G_2$) | [W] | Unconditional; finite étale transporter preserving $hB' \equiv hB \pmod p$, Nullstellensatz, Hensel's lemma, and Lemma 3.4. |
| Lemma 4.11 (Common Tamagawa Volume Identity) | [W] | Unconditional; local disintegration, product formula, $\tau(G_2) = 4$ ([BSS]), and monotone class theorem. |
| Lemma 4.12 (Second-Group Cusp Bound) | [W] | Unconditional; elementary lattice counting on $\mathcal{B}_q$ using Lemma 4.8. |
| Lemma 4.13 (Dropping Global Exclusions) | [W] | Conditional on **(O2)** (via Corollary 4.6's small-squareclass averaging for the second cube); uses Lemma 4.5 and Chebyshev's inequality. |

## Section 5: Quadratic Twist Orbits, Root-Number Balance, and $> 5/6$ Full BSD

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 5.1 (Average Rank $< 0.89$ and $> 5/6$ Full BSD by Conductor) | [W] | Part (i) ($\limsup \mathbb{E}[r_5] \le 0.888257 < 0.89$) conditional on **(O1)** only (via Theorems 3.1 ($n=5$) and 5.2 and $5$-parity [DD]); parts (ii)–(iii) ($\ge 0.836595 > 5/6$ full BSD, $> 20.21\%$ rank $0$, $> 25.60\%$ rank $1$) additionally use **(O3)** at $q = 5$. Linear-programming reduction from $F$ checked in Lean (`Parity.lean`). |
| Theorem 5.2 (Balanced Twist-Orbit Matching) | [W] | Conditional on **(O1)** only; uses Theorems 2.6, 2.7, and 3.1, Lemma 5.3, local root-number formulas ([Deligne], [Tate], [Rohrlich], [Halberstadt], [Cowan]), and exact integer/rational interval arithmetic certified in Appendix C ($F \ge 0.539146282 > 0.539$). |
| Lemma 5.3 (Independent Linear Randomness Inside the Cubic Phase) | [W] | Unconditional; local character sums and $p$-adic Hensel shifts at $p \ge 5$, $p = 3$, and $p = 2$ ([Cowan]). The dyadic $j = 0$ congruence $\Delta(16a, 16b)/2^{12} \equiv 5 \pmod 8$, non-product mixture $\frac{1}{2}\mathrm{Unif}(\mathbb{F}_2^2) + \frac{1}{2}\delta_{(0,1)}$, and exact doubled Walsh multipliers $(2, +1, -1, -1)$ are also checked in `scripts/verify_all.py` and Lean (`Parity.lean`). |

## Section 6: Joint $2$-Selmer Laws, $2^\infty$-Selmer Towers, and Uniform Goldfeld

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma 6.1 (Role of Level Four) | [W] | Unconditional; Kummer cocycles, Poitou–Tate duality, and $H^1(S_3, \operatorname{End}(M)) = 0$. |
| Proposition 6.2 (Selmer Defect Principle) | [W] | Unconditional; Poitou–Tate duality and supermodularity on the subspace lattice. |
| Lemma 6.3 (Dual Localization Surjectivity) | [W] | Unconditional; character expansion and Proposition 6.2. |
| Theorem 6.4 (Gap Concentration and Exponential Moments) | [W] | Unconditional; simultaneous induction on steps and dimension via Lemma 6.3. |
| Corollary 6.5 (Negative-Defect Vanishing) | [W] | Unconditional; uses Lemma 6.3, Theorem 6.4, stopping-time filtration avoiding future conditioning, and a binomial tail bound. |
| Lemma 6.6 (Boundary Markov Transition) | [W] | Unconditional; Lagrangian transition calculus ([KMRM]). Transition sum-to-one checked in Lean (`GoldfeldAndPrimeTwists.lean`). |
| Proposition 6.7 (Stationary Distribution, Moments, and Mixing) | [W] | Unconditional; detailed balance, Witt's extension theorem, monotone coupling, and two-stage hitting-time bound. Detailed balance and moment recurrence checked in Lean (`GoldfeldAndPrimeTwists.lean`). |
| Lemma 6.8 (Full Module Image) | [W] | Unconditional; representation theory of absolutely irreducible $\mathbb{F}_2[G]$-modules. |
| Lemma 6.9 (Arithmetic Box Conditional Evaluation and Completion-Count Uniformity) | [W] | Conditional on **(O2)**; uses Lemma 6.8, effective Chebotarev ([LO]), and completion-count backward induction across slots. |
| Theorem 6.10 (Independence of Pair Evaluations with Arbitrary Colors) | [W] | Conditional on **(O2)**; Fourier inversion, Cauchy–Schwarz, Lemmas 6.8 and 6.9, and effective Chebotarev ([LO]). |
| Theorem 6.11 (Joint $2$-Selmer Law with Arbitrary Splitting-Field Intersections) | [W] | Conditional on **(O2)**; uses Lemmas 6.1, 6.6, 6.8, 6.9, and 6.13, Theorem 6.4, Corollary 6.5, Proposition 6.7, Theorem 6.10, probability-1 arithmetic-realizability transfer to the auxiliary independent-matrix space, and Hölder's inequality across modules. |
| Corollary 6.12 (Factorization of Mixed Moments for Rational Twists) | [W] | Conditional on **(O2)**; direct consequence of Theorem 6.11 and Proposition 6.7 when $a_i/a_j \notin \mathbb{Q}^{\times 2} \cup \Delta_E \mathbb{Q}^{\times 2}$. |
| Lemma 6.13 (Injectivity of the Ramification-Sum Map) | [W] | Conditional on **(O2)**; uses Lemmas 6.1 and 6.9, Theorem 6.4, Corollary 6.5, pivot-coordinate defect bounds, and Rankin's lower tail. |
| Theorem 6.14 (Uniform Goldfeld with Log-Power Saving) | [W] | Conditional on **(O2)** and **(O3)**; uses Theorems 6.11 and 6.15, parity flip ([KMR]), and **(O3)** at $q = 2$. |
| Theorem 6.15 (Joint Law of $2^\infty$-Selmer Towers) | [W] | Tower law conditional on **(O2)** (rank and BSD assertions additionally use **(O3)**); uses Theorem 6.11, Lemmas 6.13, 6.16, 6.17, 6.19, and 6.20, Proposition 6.18, and Cauchy–Schwarz cube reduction. |
| Lemma 6.16 (Relaxed Graph Matrix and Successive Obstructions) | [W] | Unconditional; Poitou–Tate duality, precision-$1 \to n$ probe scaling, and alternating block-diagonalization over $\mathbb{Z}/2^{n_0-1}\mathbb{Z}$ ([Smith1]). |
| Lemma 6.17 (Group-Ring Matrix on a Cube of Twists) | [W] | Unconditional; inflation–restriction and Lemma 6.16 over multiquadratic extensions. Cube alternating-sign extraction checked in Lean (`GoldfeldAndPrimeTwists.lean`). |
| Proposition 6.18 (Last-Switch Reciprocity Formula) | [W] | Unconditional; Shapiro's lemma and Brauer reciprocity. |
| Lemma 6.19 (Central-Involution Cancellation) | [W] | Unconditional; Nakayama's lemma, Lemma 6.8, normal $3$-subgroup invariance, and central commutators. |
| Lemma 6.20 (Selecting Split Probes for Arbitrary Pairings) | [W] | Conditional on **(O2)**; inertia detection, Lemma 6.13, and effective Chebotarev ([LO]). |
| Theorem 6.21 (Uniform Goldfeld without rational $2$-torsion) | [W] | Conditional on **(O1)**, **(O2)**, and **(O3)**; uses Lemma 6.27, Proposition 6.29, parity flip, Corollary A.8(iii), and **(O3)** at $q = 2$. |
| Theorem 6.22 (Uniform Exponential Moments of $s_2$ and All Rank Moments) | [W] | Exponential moments conditional on **(O1)** and **(O2)** (rank moments additionally use **(O3)**); uses Theorem 6.21, Lemma 6.30, Corollary A.8(iii), and explicit Rankin-product bounds. |
| Proposition 6.23 (Residual-Probe Group-Ring Matrix) | [W] | Unconditional; cone complex over $(\mathbb{Z}/2^n\mathbb{Z})[\Delta]$, torsion-filtration vanishing at $\mathcal{P}$, Poitou–Tate duality ([NSW]), split injectivity of $d^2|_P$, and Shapiro's lemma. |
| Lemma 6.24 (Single Top-Entry Cancellation) | [W] | Conditional on **(O1)** and **(O2)**; uses Propositions 6.18 and 6.23, Corollary A.8(iii), Cauchy–Schwarz, and effective Chebotarev. |
| Lemma 6.25 (Cassels–Tate Variation Formula on Moving Kernels) | [W] | Unconditional (valid for arbitrary $E[2]$, no irreducibility assumed); local cochain computation via Morgan–Smith ([MS], [Morgan]). |
| Lemma 6.26 (Coset Equidistribution of the First Pairing) | [W] | Conditional on **(O1)** and **(O2)**; uses Lemma 6.25, Corollary A.8(iii), and effective Chebotarev. |
| Lemma 6.27 (Large Non-Hermitian Regime) | [W] | Conditional on **(O1)** and **(O2)**; subspace counting and Lemma 6.26. Exponent identity and $D_0$-saving checked in `scripts/verify_all.py` and Lean (`GoldfeldAndPrimeTwists.lean`). |
| Lemma 6.28 (Bounded $(h, \rho)$ Hermitian Regime) | [W] | Conditional on **(O1)** and **(O2)**; uniform Hermitian radical constraints and Lemma 6.26. |
| Proposition 6.29 (Halving the Radical Pairs at Every Level $j \ge 2$) | [W] | Conditional on **(O1)** and **(O2)**; uses Proposition 6.23, Lemmas 6.24, 6.27, and 6.28, signed Gauss-sum observable $Z = (-2)^v$, $(a+1)$-th moment uniform integrability, and Lagrange parity interpolation. Signed Gauss-sum and cutoff exponent checked in Lean (`GoldfeldAndPrimeTwists.lean`). |
| Lemma 6.30 (Exponential Moment Bound on Enlarged Bin Boxes) | [W] | Conditional on **(O1)** and **(O2)**; uses Lemmas 6.25 and 6.26, Corollary A.8(iii), permutation expansion, and effective Chebotarev. |

## Section 7: Uniform Small Prime Twists for Every Elliptic Curve over $\mathbb{Q}$

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 7.1 (Small Prime Twists for Irreducible $2$-Torsion) | [W] | Conditional on **(O1)**, **(O2)**, and **(O3)**; derived by averaging Theorem 7.2 over local profiles. |
| Theorem 7.2 (Local Profile Refinement for $E(\mathbb{Q})[2] = 0$) | [W] | Conditional on **(O1)**, **(O2)**, and **(O3)**; uses Lemmas 7.3 and 7.4, Theorem 7.5, and **(O3)** at $q = 2$. Exact polynomial lower bounds checked in `scripts/verify_all.py` and Lean (`GoldfeldAndPrimeTwists.lean`). |
| Lemma 7.3 (Moving-Kernel Selmer Bounds) | [W] | Unconditional; three-Lagrangian parity and duality ([KMR]). |
| Lemma 7.4 (Frobenius Cell Distribution and Fourier Cancellation) | [W] | Conditional on **(O1)** and **(O2)**; uses Lemma 6.25, Corollary A.8(iii), central involutions, and effective Chebotarev ([LO]). |
| Theorem 7.5 (Radical Subspace Law on Moving Kernels) | [W] | Conditional on **(O1)** and **(O2)**; uses Lemma 7.4 and polynomial interpolation of radical moments. |
| Theorem 7.6 (Small Prime Twists for Every Elliptic Curve over $\mathbb{Q}$) | [W] | Conditional on **(O2)** and **(O3)** (plus **(O1)** when $E(\mathbb{Q})[2] = 0$, via Theorems 7.1 and 7.2); for $E(\mathbb{Q})[2] \ne 0$, uses Lemma 7.9, Propositions 7.14 and 7.15, Kenku's theorem ([Kenku]), and **(O3)** at $q = 2$. |
| Lemma 7.7 (Removing Rational Torsion at Admissible Vertices) | [W] | Unconditional; local Kummer spaces and reciprocity ([KMR]). |
| Lemma 7.8 (Duality Along an Admissible $2$-Isogeny) | [W] | Unconditional; perfectness and adjointness of the Cassels–Tate pairing ([Milne]). |
| Lemma 7.9 (Full-Vertex Row Law and Direct Criterion) | [W] | Conditional on **(O2)**; uses Lemma 6.25, squaring argument in multiquadratic comparison model, and effective Chebotarev. |
| Lemma 7.10 (Rectangular Block Law and Length-Three Commutator) | [W] | Unconditional (comparison-model law); squaring argument and length-$3$ Galois commutator $[[\sigma,\tau],\rho]$. |
| Lemma 7.11 (Full Left Rank of the Partially Symmetric Rectangle) | [W] | Unconditional; moment bounds and Cauchy–Schwarz yielding $\mathbb{P}(c = 0) \ge 1/81$. Alternating-matrix identity and Cauchy–Schwarz bound checked in `scripts/verify_all.py` and Lean (`GoldfeldAndPrimeTwists.lean`). |
| Proposition 7.12 (Transfer to Rank Test at Admissible Vertices) | [W] | Conditional on **(O2)**; uses Lemmas 7.10 and 7.11, moment-to-tail square completion, $(K+t+1)$-uniform integrability, polynomial truncation, and effective Chebotarev. |
| Lemma 7.13 (Strict Space and Excess) | [W] | Unconditional; inertia injection and Lemma 7.3. |
| Proposition 7.14 (Antisymmetry Across Every $2$-Isogeny) | [W] | Unconditional; Lemma 7.13, $\mathcal{A}_i$ / $s_i = 1$ radical dichotomy, and Cassels–Tate duality along $\phi$ and $\phi'$. |
| Proposition 7.15 (Success at Split Vertices) | [W] | Conditional on **(O2)**; uses Lemmas 7.10, 7.11, and 7.13, Proposition 7.12, pivot-row/column deletion, and length-$3$ commutators. |

## Appendix A: Fixed-Ramification Number-Field, Class-Group, and Selmer Bounds from Effective Vojta

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma A.1 (Trace-zero lattices and dual separation) | [W] | Unconditional; fixed $\mathbb{Q}(i)$-rational isomorphism $A : \mathbb{C}^d \to \mathcal{V}$, trace pairing, Gram determinant, and algebraic-integer norm lower bound. |
| Lemma A.2 (Pairwise Fourier equidistribution and mesh avoidance) | [W] | Unconditional; Poisson summation in the fixed $A$-coordinates, Lemma A.1, and Chebyshev's inequality. |
| Theorem A.3 (Fixed-ramification bound) | [W] | Conditional on **(O1)** (empty boundary); uses Lemmas A.2, A.4, and A.5 and Hermite's finiteness theorem. |
| Lemma A.4 (Thin slice with a moving rational normal) | [W] | Unconditional; Minkowski's second theorem, Voronoi covering, and rational grid averaging. |
| Lemma A.5 (One Jacobian for all pairs and flags) | [W] | Unconditional; local parameter valuation bound on a common resolution. |
| Corollary A.6 (Discriminant multiplicity) | [W] | Conditional on **(O1)**; direct corollary of Theorem A.3. |
| Corollary A.7 (Weak Malle upper bound) | [W] | Conditional on **(O1)**; tame relative inertia index bound and Theorem A.3 ([Malle]). |
| Corollary A.8 (Class-group torsion, nonabelian $H^1$, and Selmer groups) | [W] | Conditional on **(O1)**; Hilbert class field theory, cocycle fixed fields, and Theorem A.3. |

## Appendix B: Uniform Multivariate Polynomial Contact Sieve from Effective Vojta

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma B.1 (Properties of Local Evaluation Depth and Gauss Multiplicativity) | [L]/[W] | Unconditional; Gauss valuations over $\mathbb{Z}_p[Z]$. Full integer-polynomial local evaluation depth and Gauss multiplicativity formalization checked in Lean 4.36.0 (`LocalDepth.lean`). |
| Lemma B.2 (Polynomial Zero Counting) | [W] | Unconditional; Schwartz–Zippel induction on the number of variables. |
| Lemma B.3 (Multivariate Box-Grid Discrepancy) | [W] | Unconditional; telescoping product-measure comparison for Lipschitz and coordinatewise-bounded-variation functions. |
| Theorem B.4 (Uniform Spacing with Moving Coefficients) | [W] | Conditional on **(O1)** (over $\mathbb{Q}$, $d = 1$); Hironaka resolution ([Hironaka1964]), Lemma B.5, univariate interpolation, and Noetherian induction. |
| Lemma B.5 (Logarithmic-Differential Lower Bound) | [W] | Unconditional; Hasse-derivative logarithmic differentials and local Weil-function bounds ([Vojta1987]). |
| Lemma B.6 (Finite-Direction Slicing) | [W] | Unconditional; base-$m$ monomial curves and Vandermonde valuation bounds. |
| Theorem B.7 (Multivariate Tail and Profinite Moment Bounds) | [W] | Conditional on **(O1)**; uses Lemmas B.1, B.2, and B.6 and Theorem B.4. |
| Theorem B.8 (Multivariate Total Variation on the Complete Record) | [W] | Conditional on **(O1)**; uses Lemmas B.1–B.3 and Theorem B.7. |
| Corollary B.9 (Multivariate and Simultaneous $k$-Free Sieve) | [W] | Conditional on **(O1)**; uses Lemma B.1(iii) and Theorem B.8. |
| Remark B.10 (Sharpness of $B^{-1+1/k+\varepsilon}$ on the Full Record) | [W] | Unconditional; prime number theorem on $(B^{1/k}, 2B^{1/k}]$. |

## Appendix C: Reproducibility and Exact Arithmetic Certification

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Exact-arithmetic lower bound $F \ge 0.539146282 > 0.539$ (Theorem 5.2) | [W] | Exact integer and rational interval arithmetic (`scripts/balance.py` with $P = \{2,3,5,7,11,13,17\}$, outside prime cutoff $5{,}000$, mesh $S = 10^{12}$, and dyadic $j = 0$ doubled Walsh multipliers $(2, +1, -1, -1)$); no floating-point rounding or random sampling. |
| End-to-end algebraic and numerical verification suite (`scripts/verify_all.py`) | [W] | Exact integer/rational checks for Lemma 5.3, Theorem 5.2, Corollary 3.2, Lemma 4.9, Lemma 6.27, Lemma 7.11, and Theorems 7.1–7.2 and 7.6; double-precision checks for $\sqrt{3}$ and $c_\infty$. |
| Direct matching calculation (Section 5) | [W] | `scripts/check_matching.py` groups shifts by cosets, counts both signs in each time interval, and uses rational rounding. It recovers all six dyadic rows and the same exact fractions as `balance.py` through both 17 and 19. The lower bounds for the two groups are 0.539146282 and 0.544808672. |
| Lean 4.36.0 formalization | [L] | 69 audited declarations include 63 supporting results and 6 explicit conditional statements. The six headline conclusions enter the model as assumptions. The scripts are separate from the Lean proofs. |

## Paper-to-Lean Map (`Lean/EllipticCurvesByConductor/`, 69 Audited Declarations)

| Paper statement | Lean declaration(s) | Fidelity |
| --- | --- | --- |
| Section 5, archimedean ratio | `beta_integral_eq`, `archimedean_beta_ratio`, `archimedean_beta_integral_ratio` | Exact beta-integral identity. The reduction of volumes to integrals is written. |
| Section 5, enlarged twisting set | `parity_matching_nineteen` | Five numerical deductions from the explicit matching bound on a real variable. The finite calculation and its use in the distributional argument are separate. |
| Section 7, Euler product for $c_\infty$ | `reciprocal_product_eq_odd`, `prime_twist_product` | Exact identity for $0\le q<1$ and its specialization to $q=1/2$. |
| Corollary 2.12 & Section 5 (local Euler masses $I_p(1) = 1 - p^{-10}$ & moment phase transitions $q_0, q_1$) | `local_euler_mass_p2`, `local_euler_mass_p3`, `local_euler_mass_prime`, `moment_phase_transition_exponents` (`Parity.lean`) | Full algebraic identities & thresholds (`[L]`, unconditional) |
| Corollary 3.2 ($5$-Selmer rank & corank inequalities) | `five_selmer_rank_linear_bound`, `five_selmer_corank_indicator_bound`, `five_selmer_avg_rank_and_corank` (`SelmerAndGeometry.lean`) | Full statement (`[L]`, unconditional) |
| Lemma 4.8 (symmetric-similitude identity & isotropic vanishing) | `similitude_self_adjoint`, `lemma_4_8_symmetric_similitude`, `lemma_4_8_isotropic_plane_vanishing` (`SelmerAndGeometry.lean`) | Full algebraic core (`[L]`, unconditional) |
| Lemma 4.9 (7-column local $G_2$-orbit table) | `splitting_degree_sum_four`, `lemma_4_9_local_orbit_table` (`SelmerAndGeometry.lean`) | Full table equality (`[L]`, unconditional) |
| Lemma 5.3 & Theorem 5.2 (dyadic $j = 0$ mod-$8$ congruence, Walsh transform, and matching consequences) | `dyadic_good_case2_mod8`, `dyadic_good_case2_characters`, `walsh_orthogonality`, `walsh_involution`, `j0Mixture_weights`, `j0Mixture_prob`, `dyadic_j0_walsh_transform`, `five_selmer_even_excess`, `five_selmer_odd_excess`, `parity_matching_from_F_gt_539`, `parity_matching_consequences` (`Parity.lean`) | Full algebraic & Walsh core (`[L]`, unconditional); full $P \le 17$ enumeration verified in `scripts/balance.py` |
| Proposition 6.7 (boundary Markov chain) | `boundary_transition_sum_one`, `boundary_detailed_balance`, `boundary_markov_recurrence` (`GoldfeldAndPrimeTwists.lean`) | Transition, detailed balance, and moment recurrence (`[L]`, unconditional) |
| Lemma 6.17 (cube alternating sign & top extraction) | `cube_alternating_sign_identity`, `cube_group_ring_top_extraction` (`GoldfeldAndPrimeTwists.lean`) | Full algebraic core (`[L]`, unconditional) |
| Lemma 6.27 ($C_3$ Grassmannian exponent, sharp $b = 2$ bound $\le 4$, & $D_0$-saving) | `c3_grassmannian_exponent_identity`, `c3_grassmannian_b2_nat_bound`, `c3_grassmannian_bounds` (`GoldfeldAndPrimeTwists.lean`) | Full identity & regime bounds (`[L]`, unconditional) |
| Proposition 6.29 (signed Gauss sum & Lagrange cutoff) | `signed_gauss_sum_cancellation`, `lagrange_cutoff_exponent` (`GoldfeldAndPrimeTwists.lean`) | Full algebraic cancellation & decay exponents (`[L]`, unconditional) |
| Theorems 7.1–7.2 (prime-twist polynomial & $S_3$ bounds) | `prime_twist_polynomial_bounds`, `s3_prime_twist_identities` (`GoldfeldAndPrimeTwists.lean`) | Full polynomial lower bounds (`[L]`, unconditional) |
| Lemma 7.11 & Theorem 7.6 ($\mathbb{P}(c = 0) \ge 1/81$ & proportion chain) | `alternating_T3_T2_identity`, `one_over_81_scalar`, `rational_cauchy_schwarz`, `cauchy_schwarz_one_over_81`, `t2_lower_bounds_a_ge_3`, `prime_twist_rational_torsion_chain` (`GoldfeldAndPrimeTwists.lean`) | Full Cauchy–Schwarz derivation & chain (`[L]`, unconditional) |
| Proposition 7.14 & Theorem 7.6 (antisymmetric edge invariant & Kenku walk) | `antisymmetric_edge_invariant`, `kenku_nonbacktracking_walk_wins` (`GoldfeldAndPrimeTwists.lean`) | Full combinatorial walk & trichotomy (`[L]`, unconditional) |
| Lemma B.1 (Gauss valuation & local evaluation depth) | `le_gaussVal_iff`, `gauss_valuation_additive`, `gaussVal_C_mul`, `localGaussVal_congr_mod`, `localGaussVal_le_eval`, `localGaussVal_mono`, `localGaussVal_stabilizes_at_eval`, `localEvalDepth_le_eval`, `localGaussVal_eq_eval_of_depth_le`, `localGaussVal_strictMono_lt_depth`, `localEvalDepth_const_mul`, `localGaussVal_mul`, `localEvalDepth_mul`, `local_eval_depth_properties` (`LocalDepth.lean`) | Full statement (`[L]`, unconditional) |
| Headline Theorems A–F | `theorem_A`, `theorem_B`, `theorem_C`, `theorem_D`, `theorem_E`, `theorem_F` (`Paper.lean`, over typed `Prop` interfaces in `Hypotheses.lean`) | Not a formalization of Theorems A–F. The analytic and cohomological conclusions are hypotheses (fields of `EllipticConductorModel`); Lean checks only that the listed identities compose with them (`[L]` for that composition). The proofs of Theorems A–F remain `[W]` |
