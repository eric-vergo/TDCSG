# What survives sampling a path?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Independent review.** The [cubic itinerary](cubic-itinerary.md) and
[logistic rim](rim-resolution.md) claims hold with the stated hypotheses.
The [new tests](../../scripts/reviews/PathReview.lean) use `import TDCSG`.
The source inspection, build, new tests and their axiom checks preceded
comparison with the two guides and author scripts.

## What one slope proves at a fixed seed

For $n\ge3$ with $\varphi(n)=6$, fix an irrational real slope $a$ in
the rotation field with $0<a<1$. At one placement, all four words
are active at the initial point $p$. Against the identity frame their
translations give short shifts there. Subtracting $(a-1)v$ from $av$
recovers $v$, and the third shift gives $a^2v$. Thus `line_at_base`
forces a full real subfield line in the rational span at the **same**
radius, with cutoff $\delta\ge|v|$.

By `fixed_base_iff`, to get `Common n r p` it suffices to place this
one slope at $p$ for each $r+\varepsilon$ with $0<|v|<\varepsilon$.
The converse follows directly. This uses four-word placements.
Starting from shrinking ordinary two-word placements at varying
bases requires the separate compactness argument in `lines_of_small`.

At seven, `return_menu` checks the actual trajectory from zero above
$1.623576155884372$. Even arbitrary words from a fixed finite list,
chosen anew at each mark, hit any fixed translate of a rational span
of two vectors only finitely often under the unrestricted affine action.
This covers active cuts, including any fixed finite subdivision of the
signed blocks. Yet reversing the path so far gives an active return to
zero from every mark. Those returns require infinitely many distinct
words. The square schedule is supplied externally. Neither a first-return
rule nor attainment at the first radius follows.

## How much past can remain hidden?

Use the positive logistic word with centers zero and one, $n>0$ and
$0<h\le1/100$. In each window the maximum separated set size equals
the maximum number of disjoint open dynamical balls centered on the
two-sided layer and the minimum number needed to cover it. Cover
centers may be anywhere in the plane. At order seven and $h=1/2000$,
`windows` gives 18 classes at $h/8$ and two at $7/10$ for one observation.
It also rules out two classes at $h/8$ for zero observations.
The fine window $134h^2<\varepsilon\le h/8$ requires $h<1/1072$.

In `binary_pasts`, arbitrary binary histories give distinct physical
seeds. The construction fixes the upper side and every nonnegative
half-step mark. A different last incoming bit separates two seeds by
at least $h/4$ at time zero. From the next full word onward all pairs
stay within $134h^2$. Pairs with the same last bit satisfy that bound
even at time zero. Thus full entropy at fine resolution is compatible
with an entire family of indistinguishable pasts under forward sampling.

**Next test for erasures.** For $m$ known observation times in $c$
consecutive runs, test the prediction $2^c9^m$ in the fine window.
Each run needs one initial side, and an unobserved edge in each gap
could supply the requisite side change. This extension is unverified.
Intermediate tolerances between $h/8$ and $24h$ also remain open.

## Reproduction

The build and all three scripts passed. Axiom checks on the 37 public
theorems across the seven source files and the 16 downstream theorems
reported only `propext`, `Classical.choice` and `Quot.sound`.
These checks use Lean elaboration and axiom inspection. Separate kernel
replay belongs to the integrated verification.

```sh
review_paths_lake() {
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake "$@"
}
review_paths_lake build TDCSG
for name in CubicItinerary RimResolution PathReview
do
  review_paths_lake env lean -DwarningAsError=true scripts/*/"$name.lean"
done
{
  echo 'import TDCSG'
  awk '/^theorem / {print "#print axioms TDCSG.CriticalRadius.Sturmian.CubicItinerary." $2}' \
    TDCSG/CriticalRadius/CubicItinerary*.lean
  awk '/^theorem / {print "#print axioms TDCSG.Smoothing.Horseshoe.Rim." $2}' \
    TDCSG/Smoothing/RimResolution*.lean
} | review_paths_lake env lean --stdin
review_paths_axioms() {
  {
    cat "$1"
    awk -v ns="$2" '/^theorem / {print "#print axioms " ns "." $2}' "$1"
  } | review_paths_lake env lean --stdin
}
review_paths_axioms scripts/critical-radius/CubicItinerary.lean CubicItineraryChecks
review_paths_axioms scripts/reviews/PathReview.lean TDCSG.PathReview
```

[The rim script](../../scripts/smoothing/RimResolution.lean) includes its axiom checks.
[The cubic script](../../scripts/critical-radius/CubicItinerary.lean) also checks a separate
two-word path on the segment and the empty alphabet and zero-scale controls.
