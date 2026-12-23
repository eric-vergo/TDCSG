# Referee report on the fivefold charts and radius inverse

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the Lean definitions and proofs, rebuilt all fifteen chart
modules and both public imports in a separate build directory, then ran
the four original scripts. I tested the public API through `import TDCSG`
before comparing the results with the notes. The [chart](walls-star-model.md),
[exceptional radius](walls-star-exception.md), [triangle](walls-star-triangle.md)
and [finite inverse](inverse-synthesis.md) claims agree with their stated
hypotheses. The [independent tests](../../scripts/reviews/StarInverseReview.lean)
are in `TDCSG.StarInverseReview`.

## Which hypotheses matter?

* **Criticality.** Write $R$ for the first infinite radius. Above $R$,
  the threshold test characterizes membership in each chart of an
  infinite orbit. The finitely many contacts are taken within one
  rotation index. At $R$, `critical_contacts` exhibits an index of
  the zero seed with infinitely many actual contacts. Even the
  minimizing singleton $\{0\}$ occurs infinitely often there. The
  inverse only needs the implication from orbit membership to the
  threshold bound on the smaller side. In `strict_separation` the
  entire smaller squared-distance set is a proper subset of the
  larger persistent set even when the smaller radius is $R$.
  Infinitude matters. At radii four and five, seed seven gives the
  same singleton in chart zero by `exterior_chart`.
* **Occurrence.** Exact patches test absences as well as occupied
  sites. When repetition fails, a finite set of occupied sites alone
  can witness it. At a placement minimum above $R$ there can be zero copies
  in a given chart. The converse from finitely many occurrences to a
  minimum requires at least one copy. Failure at a radius is
  existential over seeds and indices. Other seeds can have all five
  charts repetitive there.
* **Pair data.** At $(18+\varphi)/4$, `directed_pairs` gives identical
  sets of directed differences in the exceptional chart and in each
  of five repetitive charts of a second seed. The exceptional triangle
  occurs once in the former and never in the latter. Even keeping
  directions loses the information about which pairs share sites.
  At four the squared distance 25 does distinguish the tip chart from
  every repetitive chart.

## What the finite inverse observes

For a nonempty bounded reading set within Hausdorff error $\epsilon$
of two nonempty crops, $2\epsilon(1+\max(r,s))^2<5$ forces **equality
of their exact squared-distance sets** by `same_exact_record`. The proof
uses the midpoint of two candidate squared distances and the
arithmetic gap. The observed set need not be closed. Dropping either size condition
on the observed set makes the real Hausdorff convention consequential.
By `invalid_record`, an empty or unbounded set fits every radius
$r\ge R$ at zero error for $N\ge1$.

For every sufficiently large $N$, `simultaneous_crops` keeps the same
seed, centre and exact points in all five radius-$N$ crops, including
the three exceptional sites in chart zero. At a larger radius chosen
**after** $N$, all charts repeat and the persistent spectrum strictly
increases. Thus even this finite observation cannot identify repetition
or the exact radius. The $C/N$ bound uses a calibrated, complete crop.
The proof gives neither a numerical $C$ nor a matching lower bound on
the ambiguity. A next test is to bound the first new threshold among
labels in the crop of the triangle seed as $N$ grows.

## Reproduction

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build +TDCSG
for name in StarModel StarException StarTriangle StarMeter StarInverseReview
do
  caffeinate -i lake env lean scripts/*/"$name.lean" || exit 1
done
~~~

The 121 public chart results, 33 original script results and seven
independent tests reported only `propext`, `Classical.choice` and
`Quot.sound`. This review covers the chart mathematics and the finite
inverse. It excludes the illustrations and the separate comparisons
with other experiments in the synthesis.
