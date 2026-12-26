# Elliptic Curves by Conductor: Asymptotics, Selmer Moments, Goldfeld's Conjecture, and the Birch–Swinnerton-Dyer Formula

This paper studies elliptic curves ordered by conductor and the ranks of their twists. Under the external hypotheses listed below, it gives conductor and minimal-discriminant asymptotics over $\mathbb Q$ and varying number fields, first moments of $n$-Selmer sizes for $n=2,3,4,5$, and a second moment of $15$ for the size of the $2$-Selmer group. The root-number estimate gives average rank below $0.89$ and the full Birch–Swinnerton-Dyer (BSD) formula for more than $5/6$ of elliptic curves over $\mathbb Q$ by conductor.

**The twist results have different ranges.** For curves $E/\mathbb Q$ with $E(\mathbb Q)[2]=0$, the uniform Goldfeld theorem gives limiting proportions $1/2$ each for ranks zero and one, with every fixed positive integral rank moment tending to $1/2$. The separate theorem on signed prime twists gives positive proportions of each rank for every elliptic curve over $\mathbb Q$, including curves with rational $2$-torsion. Both results have the conductor and interval conditions below.

The 104-page manuscript uses three external inputs on effective truncated Vojta, the extended Riemann hypothesis, and BSD from low Selmer corank. The [hypothesis table](#external-hypotheses-and-formalization-status) lists the inputs to each result and the scope of the Lean 4.36.0 library.

Nick Etz and Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 104 pp.)](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.pdf) · [LaTeX source](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex) · [Proof audit](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/EllipticCurvesByConductor.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt) · [Verification log](scripts/VERIFICATION-LOG.txt)

## The results

The paper establishes six headline theorems (Theorems A–F), together with two self-contained appendices deriving the fixed-ramification Selmer bounds (Appendix A) and uniform multivariate polynomial contact sieve (Appendix B) directly from effective truncated Vojta, and an exact-arithmetic and Lean reproducibility appendix (Appendix C).

- **Theorem A (Conductor and minimal-discriminant asymptotics, moment transitions, and number fields; Theorems 2.6, 2.7, 2.8, and 2.10).** Proves the Brumer–McGuinness and Watkins $C X^{5/6}$ asymptotics with a power saving and full discrete-record equidistribution over $\mathbb{Q}$, extends the law uniformly to every number field $K$ of fixed degree $d$ with explicit leading constant and relative power saving for $D_K \le X^{\eta_d}$, and determines the exact phase transitions of the height-to-conductor moments $\sum_{L_E \le X}(H_E/L_E)^q$ at $q_0 = 1/12$ ($\Delta < 0$, driven by $j = 0$), $q_0 = 2/21$ ($\Delta > 0$, driven by $j = 1728$), and critical generic exponent $q = 1/6$.
- **Theorem B ($n$-Selmer first moments for $n \in \{2, 3, 4, 5\}$ by conductor over number fields; Theorem 3.1 and Corollary 3.2).** Proves that the average size of $\operatorname{Sel}_n(E/K)$ equals $\sigma(n) \in \{3, 4, 7, 6\}$ with a power saving uniformly in $1 \le Q \le X^\rho$ and definable indicator tests in $\mathbb{R}_{\exp}$ across height, minimal discriminant, and conductor orderings, yielding $\limsup \mathrm{avg}\,\operatorname{rank}(E/K) \le 21/20$ and the full BSD formula for at least $19/24$ of elliptic curves over $\mathbb{Q}$ by conductor.
- **Theorem C (Short polynomial patches and the Poonen–Rains $2$-Selmer second moment; Theorem 4.1, Corollary 4.6, and Theorem 4.7).** Proves a repeated-prime sieve for the pairs $(x,b)$ satisfying $b\equiv u\Phi(x)\pmod q$ at squarefree full modulus $q\asymp X$, with $\gcd(u,q)=1$, $|u|\le X^\eta$ and all the precision, pullback and test hypotheses of §4. The rank-one specialization counts each symmetric matrix once for odd squarefree $q$ and fixed integral symmetric $A$ of determinant $\pm1$. The paper deduces the Poonen–Rains second moment $\mathbb{E}|\operatorname{Sel}_2(E/\mathbb Q)|^2=15$ (variance $6$) with power saving in the three orderings. See the scope notice below.
- **Theorem D (Root-number parity balance, average rank $< 0.89$, and $> 5/6$ full BSD by conductor; Theorems 5.1 and 5.2).** Constructs a maximum matching of opposite root numbers inside finite quadratic-twist orbits for $P = \{2, 3, 5, 7, 11, 13, 17\}$ with exact-arithmetic certified matching fraction $F \ge 0.539146282 > 0.539$ (using the non-product $j = 0$ dyadic law $\frac{1}{2}\mathrm{Unif}(\mathbb{F}_2^2) + \frac{1}{2}\delta_{(0,1)}$), proving $\limsup \mathrm{avg}\,\operatorname{rank}(E/\mathbb{Q}) \le 0.888257 < 0.89$, the full BSD formula for $> 5/6$ ($\ge 83.65\%$) of elliptic curves over $\mathbb{Q}$ by conductor, rank $0$ on $> 20.21\%$, and rank $1$ on $> 25.60\%$.
- **Theorem E (Joint $2^\infty$-Selmer towers, uniform Goldfeld for $E(\mathbb Q)[2]=0$, and rank moments; Theorems 6.11, 6.14, 6.15, 6.21, and 6.22).** The log-power results require surjective mod-$2$ action and the conductor and exceptional-set/initial-Selmer bounds of §6; the independent joint tower law additionally requires pairwise nonisomorphic $E_i[4]$ and a common inert class. Its labelled comparison retains the actual initial spaces. Separately, for $E(\mathbb Q)[2]=0$ (both $S_3$ and $C_3$) and $N_E\le X^C$, the respective rank-zero and rank-one proportions are $1/2+o_C(1)$, full BSD holds for a proportion $1-o_C(1)$, $\mathbb E_d2^{b s_2(d)}\ll_{C,b}1$, and each fixed positive rank moment tends to $1/2$. The populations are signed squarefree twists, and the latter estimates carry no claimed log-power rate. See the scope notice below.
- **Theorem F (Uniform small prime twists in short intervals for every elliptic curve over $\mathbb Q$; Theorems 7.1, 7.2, and 7.6).** For fixed $C>0$, $0<\theta<1/2$, $N_E\le X^C$ and $X^{1/2+\theta}\le Y\le X$, take signed prime twists $d=\pm p$ with $p\nmid2N_E$ and $X<p\le X+Y$. The rank-zero and rank-one lower bounds with full BSD are respectively $c_\infty/2-o(1)$ and $c_\infty-o(1)$ for $S_3$, and $1/6-O(X^{-\theta/2})$ and $5/12-O(X^{-\theta/2})$ for $S_3$ or $C_3$. For all curves including rational $2$-torsion, the lower bound is $1/1500$ overall and $1/700$ in profiles of the corresponding parity. The stated conclusion gives a signed prime twist of each rank with $|d|=O_\varepsilon(N_E^\varepsilon)$. See the scope notice below.


### Scope and correction notice (23 December 2026)

This notice corrects the headline wording and synopsis, not the detailed theorems. The original source, PDF, Lean package and release tags remain unchanged. All claims retain their stated external hypotheses O1–O3.

**Theorem C(i), p. 6.** The phrase “full-modulus” does not remove the restrictions on the multiplier. Read C(i) with the displayed hypotheses of [Theorem 4.1](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L864-L889): for squarefree positive $q$, $X^{1-\eta}\le q\le X^{1+\eta}$, $\gcd(u,q)=1$ and $|u|\le X^\eta$. Fix the linearly independent homogeneous integral quadratic forms, degree/coefficient bound $D$, precision factor $K$, and real definable family; require the nonconstant reduced $F$ to have integral pullback of degree at most $D$, coefficients bounded by $X^D$ and content at most $D$. The record also has modulus $1\le m\le X^\eta$. Count pairs $(x,b)$, retaining presentations and excluding $F(b)=0$, with the bounded tests of 4.1. The proof's saving in the complete quadratic sum [uses invertibility of $u$ modulo $q$](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L954-L959).

The unrestricted wording is false: take $X=q$ prime, $n=N=1$, $\Phi(x)=x^2$, $u=0$ and $F(b)=1+b$. The pullback $1+qz$ is primitive and satisfies the polynomial bounds. With $m=1$ and test $T(y)=\mathbf1_{|y|\le X/4}$ ignoring the finite record, only $b=0$ contributes, with $q$ presentations. The independent real-model integral has value $q/2$ and factor $q^{n-N}=1$. Thus the discrepancy is $q/2$, not $O(q^{1-\delta})$ for any $\delta>0$. Taking $u=q$ also fails, so nonzero alone is not a replacement for the stated restrictions (use a fixed degree/coefficient bound $D\ge2$). Counting $b$ only once does not fix the example.

The [rank-one specialization, Corollary 4.6](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L969-L982) has $n\ge3$, fixed integral symmetric $A$ with $\det A=\pm1$, and odd squarefree $q$. Each matrix is counted once: for each $p\mid q$, averaging over the two unit squareclasses counts every rank-one residue twice before division, and the zero residue twice as well. O2 supplies small unit representatives. C(ii)'s second-moment computation uses the four-dimensional antidiagonal $A$, the retained range of large simple prime factors, and this rank-one corollary rather than the unrestricted multiplier assertion. This counterexample therefore does not furnish a counterexample to C(ii), nor does this notice independently verify its proof.

**Theorem E(i), p. 7.** In the signed squarefree population $0<|d|\le X$, retain $\prod_i N_{E_i}\le X^C$ and $|\Sigma|+\max_i\dim\operatorname{Sel}_2(E_i)\le\eta\log\log X$ with $\Sigma$ defined in [§6](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L1397-L1412). The [joint initial law](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L1572-L1585) handles blocks; the [independent tower](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L1671-L1680) requires pairwise nonisomorphic $E_i[4]$ and a common inert class. The labelled law keeps the actual initial subspaces and box data and samples independent uniform alternating forms on current spaces, passing to radicals. The independent parity-conditioned Poonen–Rains initial distribution describes the dimension law, not a resampling of the labelled initial spaces. The comparison is averaged against the specified class of tests, not asserted conditional on each rare individual box. E(ii) has the separately stated, unrestricted-in-the-exceptional-set $S_3/C_3$ range and $o_C(1)$ rate of [6.21–22](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L1795-L1813); O1 and O2 give the exponential moment estimate, with O3 added for rank/BSD conclusions.

**Theorem F(i), p. 7.** Replace the phrase “with twice these bounds in every local square-class profile” by “In each local profile only the entry for the rank prescribed by its parity is doubled, with the uniformity and error terms of Theorem 7.2.” See [7.1–7.2](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L2036-L2053). Both rank events are disjoint: doubling both lower bounds in the general irreducible row would give a combined proportion at least $7/6-O(X^{-\theta/2})>1$ for large $X$. A [profile](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L2022-L2026) includes the sign and all unit squareclasses at primes dividing $2N$; reversing the sign while fixing those finite classes reverses parity, and need not mean changing the sign of the same prime. The $1/700$ clause likewise applies only to profiles of the corresponding parity, as [7.6](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex#L2139-L2148) states. These are signed-prime results, not positive-prime-only results. The extra assertion about the $2$-primary part is confined to the irreducible case.

No new analytic or formal-verification claim is made by this notice.

### Stronger numerical bounds

With twisting primes through 19 the finite calculation gives
$F\ge0.544808672$ for that group of twists. The argument of Theorem 5.1
then gives an average-rank limsup below $0.887$ under (O1). With (O3)
as well, the lower proportion satisfying full BSD with rank zero or one
exceeds $0.837$. The [proof audit](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/PROOF-AUDIT.md)
distinguishes the numerical check, the analytical argument, and the
formal deductions.

## External hypotheses and formalization status

**Lean status.** The Lean does not yet prove Theorems A–F. Their statements enter as `Prop` fields of `EllipticConductorModel` in `Hypotheses.lean`, so the Lean assumes them and checks only the supporting results listed below.

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/EllipticCurvesByConductor/`) machine-checks **69 audited declarations** using only the standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), verified by `Lean/Audit.lean` and recorded in [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt):
- **57 supporting theorems** cover the algebraic, combinatorial, linear-programming, and local-depth core, including local Euler masses $I_p(1) = 1 - p^{-10}$ and Corollary 2.12 height-to-conductor moment phase transitions ($q_0 = 1/12$, $q_0 = 2/21$, $q_1 = 1/2$, and $q_1 = 1/3$), the dyadic $j = 0$ mod-$8$ congruence and non-product Walsh transform, general Walsh–Hadamard involution, $5$-Selmer rank/corank inequalities and parity-matching consequences ($< 0.89$, $> 5/6$, $> 20\%$, and $> 25\%$), Lemma 4.8 symmetric-similitude identity and isotropic vanishing, Lemma 4.9 7-column local $G_2$-orbit table, Proposition 6.7 boundary Markov detailed balance and moment recurrence, Lemma 6.17 cube alternating extraction, Lemma 6.27 $C_3$ Grassmannian exponent identity, sharp integer $b = 2$ bound ($\le 4$), and $D_0$-saving, Proposition 6.29 signed Gauss-sum cancellation and Lagrange decay, Theorems 7.1–7.2 prime-twist polynomial bounds, Lemma 7.11 Cauchy–Schwarz $\mathbb{P}(c = 0) \ge 1/81$ derivation and $1/1500$ chain, Proposition 7.14 antisymmetric edge invariant and Kenku walk termination, and the complete Appendix B Lemma B.1 Gauss-valuation and local-evaluation-depth suite.
- **6 further supporting results** prove the beta-integral ratio, Euler’s odd-factor product identity, and numerical consequences of a matching lower bound supplied explicitly as a hypothesis. See [Constants](Lean/EllipticCurvesByConductor/Constants.lean) and [Products](Lean/EllipticCurvesByConductor/Products.lean).
- **6 typed conditional headline statements** (`theorem_A`–`theorem_F` in `Paper.lean`) composing the machine-checked core over explicit `Prop` interfaces (`Hypotheses.lean`, zero `axiom`s) for the analytic/cohomological proofs and three public OpenAI preprints. These six are not formalizations of Theorems A–F: the analytic and cohomological conclusions of those theorems are fields of the model `EllipticConductorModel`, so the Lean records how the checked identities are used and does not prove the theorems. Their proofs are the written proofs in the paper.

The analytic, geometry-of-numbers, and Galois-cohomology proofs remain on paper (`[W]`). See [PROOF-AUDIT.md](papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd/PROOF-AUDIT.md) for the complete claim-by-claim status and Paper-to-Lean map.

The three non-classical external inputs are:
- **(O1)** OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A (December 11, 2026).
- **(O2)** OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions* (December 11, 2026).
- **(O3)** OpenAI, *Exact Birch–Swinnerton-Dyer formula from low Selmer corank*, Theorem 1.1 (October 7, 2026).

| Paper result | External inputs | Status |
| --- | --- | --- |
| Appendix A (Theorem A.3 and Corollary A.8) — $R^\varepsilon$ field, class-group, and Selmer bounds | (O1) (`[C]`) | Paper (`[W]`) |
| Appendix B (Lemma B.1; Theorems B.4, B.7, and B.8; Corollary B.9) — uniform multivariate contact sieve | (O1) (`[C]`) | Lemma B.1 in Lean (`[L]`); sieve on paper (`[W]`) |
| Theorem A (Theorems 2.6, 2.7, 2.8, and 2.10; Corollary 2.12) — conductor laws, number fields, and moments | (O1) (`[C]`) | Local Euler masses & phase transitions in Lean (`[L]`); full proofs on paper (`[W]`) |
| Theorem B (Theorem 3.1 and Corollary 3.2) — $n$-Selmer first moments ($n=2,3,4,5$) and $\ge 19/24$ BSD | (O1), and (O3) for BSD (`[C]`) | Cor. 3.2 inequalities in Lean (`[L]`); Thm. 3.1 on paper (`[W]`) |
| Theorem C (Theorem 4.1, Corollary 4.6, and Theorem 4.7) — patch sieve and $2$-Selmer second moment $= 15$ | (O1), and (O2) for Cor. 4.6 & Thm. 4.7 (`[C]`) | Lemmas 4.8–4.9 core in Lean (`[L]`); sieve & moment on paper (`[W]`) |
| Theorem D (Theorems 5.1 and 5.2, Lemma 5.3) — parity balance ($F > 0.539$), avg rank $< 0.89$, and $> 5/6$ BSD | (O1), and (O3) for BSD (`[C]`) | Lemma 5.3 / Walsh / deductions in Lean (`[L]`) + exact Python check |
| Theorem E (Theorems 6.11, 6.14–6.15, and 6.21–6.22) — $2^\infty$-Selmer towers and Goldfeld for $E(\mathbb Q)[2]=0$ | (O2) and (O3) for (i), plus (O1) for (ii) (`[C]`) | Algebraic/Markov/Gauss core in Lean (`[L]`); full proofs on paper (`[W]`) |
| Theorem F (Theorems 7.1, 7.2, and 7.6) — small prime twists for every $E/\mathbb{Q}$ | (O1) for (i), (O2), (O3) (`[C]`) | Polynomial, $1/81$, and Kenku core in Lean (`[L]`); full proofs on paper (`[W]`) |

## Build, verify, and reproduce calculations

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

For an existing Mathlib 4.36.0 cache, pass `--shared-packages /path/to/.lake/packages` to the verification script. After building, this optional check replays each proof module individually.

```sh
(
  set -e
  cd Lean
  ulimit -s 65536
  for name in Parity SelmerAndGeometry GoldfeldAndPrimeTwists LocalDepth Hypotheses Paper Products Constants; do
    lake env leanchecker -v "EllipticCurvesByConductor.$name"
  done
)
```

To replay the full library and its imports in an empty kernel environment, use `--fresh` with the single root module. This check takes longer. The default whole-namespace replay starts several jobs in one process and can fail on large imports.

```sh
(
  cd Lean || exit 1
  ulimit -s 65536
  LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh EllipticCurvesByConductor
)
```

Run the numerical checks separately with Python 3 and NumPy, with assertions enabled. The script counts both good dyadic cases modulo $2^{11}$, derives the Walsh multipliers, and certifies $F\ge0.539146282$ in exact arithmetic. The beta ratio and Euler product also have floating-point consistency checks here and exact Lean proofs in the library.

```sh
python3 -B scripts/verify_all.py
```

From the repository root, compare the exact rational outputs for the
two twisting sets. These checks use direct averaging over cosets and
the Walsh implementation. Both use Python 3.10 or later and NumPy.

```sh
python3 -B scripts/check_matching.py 17 --compare
python3 -B scripts/check_matching.py 19 --compare
```

Three LaTeX passes rebuild the paper and stabilize references and the table of contents. Run these commands from the repository root.

```sh
cd papers/elliptic-curves-by-conductor-selmer-goldfeld-bsd
pdflatex -interaction=nonstopmode -halt-on-error Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex
pdflatex -interaction=nonstopmode -halt-on-error Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex
pdflatex -interaction=nonstopmode -halt-on-error Elliptic-Curves-by-Conductor-Selmer-Goldfeld-and-BSD.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.

## Research drafts

- [Recovering a primary Tate–Shafarevich group](research-drafts/primary-sha-recovery/): conditional recovery from modular-symbol moments at one specified odd prime, with the valuation equality as a separate hypothesis. Source and finite example checks; not a Lean-verified extension.
- [Uniform squarefree twist law for all elliptic curves](research-drafts/uniform-squarefree-twist-law/): conditional moving-conductor law for signed squarefree twists, with the cited proof manuscripts and external inputs. Not a Lean-verified extension.
- [Selmer moments, large elementary Sha, and moving twist parity (26 December 2026)](research-drafts/large-selmer-samples-2026-12-26/): three exact draft manuscripts on parity thresholds, lower densities and moment transitions in a thin large-additive-prime sample; the unrestricted third Selmer moment remains open. Dated source provenance and finite verification notes.
