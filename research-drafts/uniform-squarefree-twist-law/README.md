# Uniform Goldfeld for all elliptic curves — conditional research draft

[Complete LaTeX manuscript](uniform-goldfeld.tex) · [Mathematical proof inputs](proof-inputs/)

## Scope

For fixed $C>0$, the draft claims that uniformly over elliptic curves $E/\mathbb Q$ of conductor $N_E\le X^C$, among signed squarefree integers $0<|d|\le X$, the proportions with $2^\infty$-Selmer corank 0 and 1 tend to one half each. On these events the cited low-corank theorem gives agreement of algebraic and analytic ranks and the exact BSD formula. The draft's exponential rank-moment conclusion follows under its uniform tail/integrability estimates. The local-profile assertion fixes the sign and unit square classes at primes of $H\le X^C$ containing all primes of $2N_E$, and permits compatible coset conditions of subpower index and polynomial modulus supported on $H$. See Theorems 1.1–1.2 for all quantifiers.

This is distinct from the existing paper's E(ii), which requires trivial rational two-torsion, and F, which treats signed prime twists, a different population and denominator. Smith's fixed-curve result on all nonzero integer parameters and the earlier OpenAI fixed-curve moment result predate this moving-conductor draft; no priority claim is made here.

## Inputs and verification

The proofs invoke OpenAI's extended Riemann hypothesis for Dedekind zeta functions (December 11, 2026), bounded-degree Vojta (December 11, 2026), and exact BSD at low Selmer corank (October 7, 2026), together with classical arithmetic duality and the supporting mathematical manuscripts in this folder. All recursively cited project manuscripts are included as TeX source, with their original proof contents and credits preserved. They are supplied as reviewable proof inputs, not separately endorsed results. The source contains the distribution, counting, isogeny, and commutator arguments, rather than just the theorem statements.

The existing public Lean library does not formalize this extension. Neither an independent proof review nor a new PDF build is claimed for this source-only draft. Compile the standalone manuscript using standard LaTeX with amsmath, amsthm, amssymb, geometry, and hyperref.

The previously published article, tags, and its Lean library are unchanged.
