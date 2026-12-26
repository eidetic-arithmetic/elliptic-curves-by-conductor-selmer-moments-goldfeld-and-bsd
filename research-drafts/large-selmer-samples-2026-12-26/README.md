# Selmer moments, large elementary Sha, and moving twist parity — research drafts

**Public draft release: 26 December 2026 (UTC).** Original research checkpoints: 25–26 December 2026 (UTC). Exact frozen source snapshot: `5d4b23dea4b188169d942820a78c306b69c1e422` of Jason1649/Math. These are manuscript drafts, not alterations to the published paper or its existing Lean library. The claims depend on the indicated analytic/arithmetic inputs; neither a complete independent proof audit nor a new headline Lean formalization was performed.

## Reading guide

- [How large a conductor permits uniform twist parity?](parity-range.pdf) ([TeX](parity-range.tex)): signed squarefree twist parity uniformly over curves of conductor at most B(X), with the draft's threshold `log(2B) = X^o(1)`. The necessity comes from constructed semistable families; the upper bound invokes the cited extended Riemann theorem for Dedekind zeta functions. Also constructs singleton positive-twist local profiles of rank at least two, including with and without rational two-torsion. Sufficiency concerns **root-number parity**, not a uniform half-and-half rank or BSD theorem.
- [Large elementary two-primary Tate–Shafarevich groups in the full family of elliptic curves](large-sha.pdf) ([TeX](large-sha.tex)): proposed positive lower proportions with prescribed two-Selmer dimension k, surjective mod-two action, rank k mod 2, full BSD, and entire two-primary Sha elementary of dimension k − (k mod 2). Its finite-cutoff lower bound is of shape `2^(−c k² − O((k+1) log(k+2)))` in conductor (c = 7/6) or height/discriminant (c = 9/2). The proof uses external ERH, truncated Vojta via the cited counting and contact-sieve companions, and exact low-Selmer-corank BSD; the theorem has a stated cutoff and these inputs have not been independently reverified here.
- [A transition at the third Selmer moment](large-additive.pdf) ([TeX](large-additive.tex)): a **thin sample**, retaining all curves up to conductor Y with at least m = floor((log Y / 2)^(1/3)) large primes of type I₀* above `Y^(1/(2m)) exp(−B)`. In this specified sample the draft obtains third size moment 135 for B > 6 log(27/8) and divergence at or below that boundary when B > 3/2, even though the limiting first Selmer-dimension distribution agrees. Higher fixed-moment transitions, surjective mod-two moments, one computably changing sample, and a full limiting two-primary tower with rank/Sha and BSD are proposed. See its exact hypotheses and alternate orderings. The proof invokes ERH, Vojta, low-corank BSD and the earlier tower argument.

**The unrestricted third size moment over all elliptic curves is still open in these sources.** In particular the third moment 135 on the thin sample does not answer the full-family question. The lower-density theorem concerns elementary two-primary Sha; a prescribed order-four factor in the full family remains beyond that proof.

Exact older proof-input source files needed for the new arguments are under [proof-inputs/](proof-inputs/), alongside the new drafts. Bibliographies retain the original research paths; companion TeX filenames are preserved here. The input manuscripts and external preprints remain at their original claim status, not newly validated.

## Original recorded research checkpoints
- [parity-range.pdf](parity-range.pdf) ([TeX](parity-range.tex)): 2026-12-25T23:52:48Z UTC source commit `0865dbfeec1a0d5d8e0dfec4478d4d17e0ba54c9`.
- [large-sha.pdf](large-sha.pdf) ([TeX](large-sha.tex)): 2026-12-26T00:14:23Z UTC source commit `46b3d5118039cd66ecb1231a06840e8a856f3957`.
- [large-additive.pdf](large-additive.pdf) ([TeX](large-additive.tex)): 2026-12-26T00:37:16Z UTC source commit `db9ed8b04fb2d8ee70f3aac51cd198adaad23680`.

## Verification
[Source pins and checksums](SOURCE-PINS.tsv); [fresh finite arithmetic replay](REPLAY.txt). The original three PARI/GP scripts are included verbatim. PARI/GP was unavailable for this release, so they were **not** freshly rerun. A separate portable exact arithmetic test checks the root-number construction's arithmetic (not root numbers themselves), singleton selectors, local Sha sign fixtures (not global descents), and symmetric-matrix images and moment recurrence/transition algebra. It does not validate the analytic arguments, complete Selmer tower or BSD. The original PDFs are exact repository bytes; no fresh LaTeX build or Lean audit. The standalone publication and previous companion editions remain untouched.

```sh
# Fresh independent subset (Python 3 + SymPy):
python3 -B check_portable_arithmetic.py
# Original tests (requires PARI/GP):
gp -fq check_parity_range.gp
gp -s 512M -fq check_large_sha.gp
gp -fq check_large_additive.gp
```

