# Referee report on phase fibres and word margins

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [phase table](physics-phase-fibre.md) and [word bounds](critical-word-margin.md)
pass independent review under their stated hypotheses. Five additional
[Lean tests](../../scripts/reviews/PhaseMarginReview.lean) use the public import
in the namespace `TDCSG.PhaseMarginReview`.

## Phase fibres

[`reach_iff_phaseTable`](../../TDCSG/Physics/PhaseFibre.lean) needs full
symmetric positions and equality of generator defects with diagonal ratios.
At least five sites or a proper even turn suffice for normalization under full
symmetry. The following tests isolate the two assumptions.

* `cyclic_false_positive` uses one five-cycle with phase $-1$. Its
  positions are transitive and its defects correct. A three-cycle with
  identity phases passes both tests but fails to commute with the generator.
* `path_false_positive` has all permutations on four sites. Trivial site
  phases accept the constant row $-i$ above the identity, although every
  attainable diagonal entry squares to one. Normalization from a proper
  even edge rejects this row.

The [original replay](../../scripts/physics/PhaseFibre.lean) covers zero, one and
two sites. Its five-site controls reverse a position while keeping the
active phase fixed. Their product-one fibres have $2^4$ and $4^4$ rows,
giving $1{,}920$ and $30{,}720$ lifts over all $120$ positions by translation.
These counts are written deductions for registered turns. Literal disk
registration and area-sector assumptions play no part in the theorem.

[Zaslavsky, §5, p. 44](https://people.math.binghamton.edu/zaslav/Tpapers/bg1.jctb1989.pdf#page=13)
gives the switching formula with $\lambda_i=d_i^{-1}$ on edges $i\to p(i)$.
[Shephard, §1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2B1A4D4DCFB1D72FAFEE818F9E0342F3/S0008414X0004462Xa.pdf/div-class-title-abstract-definitions-for-reflection-groups-div.pdf#page=1)
gives the diagonal condition for $G(m,m,n)$.

## Word margins

[`stable`](../../TDCSG/CriticalRadius/WordMarginStability.lean) uses strict
combined displacement below both gaps. The reference seed is a cyclotomic
integer. Both reference squares lie in that field and are nonintegral.
Skipped letters count toward length. `wordCost_slack` requires every letter
active. Distinct outputs stay distinct, while coincident ones can separate.
Keeping the physical conjugate pair
gives exponent $\varphi(N)/2-1$ on a quadratic in depth. In `third_order`
the exponent vanishes and the same nonzero change of seed and both radii
works at every depth.

[`seven_threshold`](../../TDCSG/CriticalRadius/WordMargin.lean) uses depth
$k+1$ for $k+2$ frames. At $B=1.623576155884372$, `seven_error` shows
that every $0\le t<B$ with at most $L$ images of zero satisfies

$$
1\le 2\cdot 10^{88}(B^2-t^2)(2L+1)^4.
$$

The separate test allowing ties requires unbounded sizes strictly below
the candidate at one fixed seed. Fix a number field containing the
rotations and the candidate square. Its degree is even by divisibility
by the cyclotomic degree. `orbit_separation` uses that degree minus two
as exponent, with one constant for all orbit bounds and nonnegative radii.

The displayed inequality directly obstructs the small-error condition in
[`transcendental_of_slow_growth`](../../scripts/critical-radius/WordMargin.lean), which
requires a violation for **every** exponent and positive constant.
`small_error_without_growth` gives the converse control at radius one.
Every smaller radius fixes zero. The small-error condition holds, yet the
same seed never has unbounded orbit sizes below the candidate.
Neither test identifies the first sevenfold radius.
[Hearn et al., p. 35](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=7)
explain the uncertainty of frontier counts.

## Verification

I rebuilt the six leaves in dependency order, then `TDCSG.Physics` and
`TDCSG` in a private overlay with the project options, including
`-DmaxSynthPendingDepth=3`. All three replays reported only `propext`,
`Classical.choice` and `Quot.sound` in the axiom checks. To replay in
a standard checkout run

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/PhaseFibre.lean
caffeinate -i lake env lean scripts/critical-radius/WordMargin.lean
caffeinate -i lake env lean scripts/reviews/PhaseMarginReview.lean
```
