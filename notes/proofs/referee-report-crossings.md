# Independent checks on crossings, return words and simultaneous twists

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the definitions and proofs, rebuilt the four roots and
typechecked all sixteen source files. I ran fresh tests through
`import TDCSG` before reading the articles and replaying their scripts.
The [review script](../../scripts/reviews/CrossingsReview.lean) uses the namespace
`TDCSG.CrossingsReview`. I found no mathematical discrepancy.

## Boundaries of the claims

1. **[Fivefold cuts](walls-cut-descent.md).** In `crossing_equality`
   the two chains join $\pm1/2$ and $\pm i/2$ respectively. Each spans
   the other's open strip and all four squared distances are $1/2$.
   The passage to a legal edge only needs distance at most one.
   `exact_five` gives a supremum on represented pairs. With
   $F=\sqrt{3+\varphi}$, `certification` gives a finite budget exactly
   for $r>0$, $r\ne F$. Nonpositive bounds include the diagonal.
   `strict_at_first` exhibits an infinite strict orbit at its own
   threshold $F$. Prescribed affine attainment at $F$ remains open.
2. **[Tenfold barrier](walls-cut-descent-ten.md).** I checked the
   signed word, strict closure of the 52 sites and transfer from the
   chord to the target in `axial_ten`. Every barrier contains the
   strict orbit of its root. Thus `unique_barrier` forces the entire
   set at budget 52. Sufficiency of 52 for all pairs remains open.
3. **[Quartic orders](critical-quartic-tracks.md).** `slope_contrast`
   realizes $\sqrt2-1$ at $(4,8)$ from one base for every enlarged
   radius and every phase. Both words are active. At $(5,10)$ the
   slope is outside the field, ruling out even one phase at any radius.
   `infimum_and_criterion` tests the infimum and the separate criterion
   for attainment. The rank hypothesis at seven remains open.
4. **[Smooth tuples](smoothing-tuple-torus.md).** `locked` excludes
   a relative half turn for identical steps. In `resonant_dense` use
   centers $0,1$, profiles $r,\sqrt2r$ and seeds $(-1,\sqrt2)$.
   The first left turn is integral and the right turns satisfy
   $a_1+2a_2=4$. In the left orbit closure the second site alone
   turns a quarter revolution. The new right turns $2\sqrt2,\sqrt6$
   are independent together with one. This gives density under common
   forward words despite both initial relations. These profiles differ
   from the logistic example in the author's script.

## Further Lean consequences

The [additional module](../../TDCSG/Walls/CutDescentLimits.lean) uses
one finite family for closed and strict tests (`two_tests`). Two
disjoint infinite strict components would violate certification.
Thus `cofinite_strict` leaves only finitely many points outside one
strict orbit. With $T$ the fivefold seed threshold, `common_limits`
and `seed_limits` give, for every infinite closed orbit $O$ at $r>F$,
$$
O'=\{T\le r\}'=\overline{\{T<r\}}.
$$
Primes denote accumulation points. Strictness on open segments
allows at most one local minimum per test (`finite_minima`).
The script's `isolated_iff` and `outside_finite` give
$\overline O=\{T\le r\}$ outside finitely many radii per cutoff
$t>F$. Existence of an isolated seed above $F$ is still open.

## Replay

All 55 review and 87 author axiom checks list only `propext`,
`Classical.choice` and `Quot.sound`. Use a checkout with the public
aggregate built for the review script.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Walls.CutDescentLimits TDCSG.Walls.CutDescentTen \
  TDCSG.CriticalRadius.QuarticTracks TDCSG.Smoothing.TupleTorusMotion
for test in CrossingsReview CutDescent CutDescentTen QuarticTracks TupleTorus
do
  lake env lean -j2 scripts/*/"$test.lean"
done
```
