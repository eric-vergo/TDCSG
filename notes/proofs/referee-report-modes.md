# Independent review of graph gaps and two-mode recovery

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**All three results pass.** I checked the definitions and proofs, built the
leaf targets and ran [eight independent tests](../../scripts/reviews/ModesReview.lean)
through `import TDCSG` before reading the author scripts and guides.
The axiom checks found at most `propext`, `Classical.choice` and `Quot.sound`.

## Calibrated graph differences

[`SingleRepeat.gap_factor`](../../TDCSG/Physics/SingleRepeatGraph.lean)
takes the product table minus the cyclic table at order 49 with common
rational weights and positive replication. At zero total, the surviving
colour counts at degree 17 give multipliers $1$ and $-1/2$ after cycling
in the factorization through $K=(abc)^5(a^2+b^2+c^2)$.
For $(1,1,-2)$, `signed_controls` and `coefficients` give column and row
gaps $-790272$ and $395136$. Negating all weights reverses the column
gap while leaving the degree-18 joint gap unchanged. For distinct full
states, `distinct_gap_eq` preserves ties at equal $K$ and
[`AnonymousGraph.gap_distinct`](../../TDCSG/Physics/AnonymousGraphNine.lean)
preserves the nine-vertex witness with its scale.

`separates_weights_iff` requires the first product to be nonzero.
`missing_colour` shows that $(1,0,-1)$ and $(2,0,-2)$ tie at **every**
degree despite different unordered weights. Requiring degree 18 at a
nonzero level remains conditional on a distinct rational pair.
[`sameWeights_of_separated`](../../TDCSG/Physics/SingleRepeat.lean)
requires separated prime exponents in both primitive directions.
For $K=6$, `nonsplit_point` excludes a rational weight triple above
the curve point $(1,9)$ by reduction modulo two. A rational root
would have even numerator and denominator. The [finiteness argument](physics-single-repeat.md)
uses Faltings externally. The split fibre at $K=-192$ remains a test of uniqueness.

## Ten logical dimensions on 27 reflected rows

[`MarkerRate.lower`](../../TDCSG/Physics/MarkerRateLower.lean) uses
the sum and difference of the **unweighted** branches for erased bit one.
Both ranks are at most nine. The nine rows avoiding that bit cannot carry the
whole isometry. The weighted squared distances to scalar blocks sum to
ten times the entanglement infidelity at the maximally mixed input. The
decoder is complete on the entire marker and receiver space.
`zero_attained_iff` and `absent_route` check that zero error is attained
exactly for orthogonal markers or an absent route, including coincident
markers in the latter case.

For normalized route amplitudes and unit pure markers let $p_*$ be the
smaller route probability and $h$ the absolute marker overlap. Testing
the more probable marker's ray gives guess error $q=p_*h^2$. For $q>0$,
`strict_sandwich` verifies an attainable error
$$
q/14400\le e<L(q)<9q/50,
\qquad L(q)=9(1-\sqrt{1-2q+2q^2})/50.
$$
With priors $9/25,16/25$ and inner product $-3i/5$,
`imaginary_overlap` gives $9/10^6\le e<L(81/625)$.
[`strict_rate`](../../scripts/continuation/Resolution.lean) correctly passes to the
infimum using a lower bound and a feasible two-mode code.
[`singleMode_optimal`](../../TDCSG/Physics/MarkerTilt.lean) fixes the
measurement and decoder and varies one real unit pair. The second strict
gain uses $0<q<1$. The [author controls](../../scripts/physics/MarkerTilt.lean)
check both endpoints and a middle row where the tail argument fails.
[`FixedOptimum`](../../scripts/physics/MarkerRate.lean) is a proposed joint-decoder
test for a fixed encoder. The sharp coefficient over all isometries
remains open.

## Reproduction

```bash
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.SingleRepeat TDCSG.Physics.MarkerRate TDCSG.Physics.MarkerTilt
for f in TDCSG/Physics/{SingleRepeat,MarkerRate,MarkerTilt}*.lean \
    scripts/*/{ModesReview,SingleRepeat,MarkerRate,MarkerTilt,Resolution}.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done
```
