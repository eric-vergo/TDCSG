# Rotations on the critical chords at orders eight and twelve

Eric Vergo and OpenAI GPT-6.3 Astra

## Theorem

At each radius in the table and every larger radius the indicated half-open
segment carries a selected irrational rotation. Put $P(t)=p^\ast+LtV$ for
$0\le t<1$. At every phase one of the listed words acts by
$P(t)\mapsto P(\{t+\tau\})$, with every letter applied inside its closed disk.

| Order | Radius | Direction $V$ | Length in chord coordinates $L$ | Rotation $\tau$ | Words |
|---|---|---|---|---|---|
| 8 | $\sqrt{10-5\sqrt2}$ | $i$ | $4-2\sqrt2$ | $2-\sqrt2$ | 5 |
| 12 | $\sqrt{40-22\sqrt3}$ | $-1-\sqrt3/2+i/2$ | $-24+14\sqrt3$ | $\sqrt3/3$ | 4 |

Use $p^\ast=1-\sqrt2/2+i(1-3\sqrt2/2)$ for order eight and
$p^\ast=(2-\sqrt3)(1-2i)$ for order twelve.
The Lean results in [Partial.lean](../../TDCSG/Suspension/Partial.lean)
are `eight_rotation` and `twelve_rotation` in `TDCSG.Suspension.Partial`,
with `eightPoint_injective`, `twelvePoint_injective`, `eight_irrational`
and `twelve_irrational`. Thus every phase has infinite orbit. A repeated
phase would give an integer multiple of the rotation number in $\mathbb Z$
with nonzero multiplier.

### Why a selection is necessary

Row numbers refer to Appendix A of the [order-eight](critical-radius-n8.md)
and [order-twelve](critical-radius-n12.md) certificates. In chord coordinates
$u=Lt$, rows 3 and 1 at order eight both apply on $[0,-4+3\sqrt2]$.
At order twelve rows 16 and 15 both apply on $[0,-19+11\sqrt3]$.
In either pair the first slope is $+1$, the second $-1$. These intervals
have positive length, so agreement at two distinct points is impossible.
Even discarding finitely many endpoints cannot make all rows a single
interval exchange. The Lean statements `eight_conflict` and
`twelve_conflict` rule out any function agreeing with all rows on their
closed domains.

## Exact words and proof

In each block start at $u=0$ and use the row or pair until its right
endpoint, applying pairs left to right. At equality choose the next row.
Take $a=L\tau$, $b=L-a$. The first two words translate by $+a$, the others
by $-b$. The change of sign occurs at $u=b$.

| Order | Rows | Right endpoint in $u$ | Shift |
|---|---|---|---|
| 8 | 6, 8 | $-4+3\sqrt2$ | $12-8\sqrt2$ |
| 8 | 14, 8 | $-8+6\sqrt2$ | $12-8\sqrt2$ |
| 8 | 2, 18 | $-2+2\sqrt2$ | $8-6\sqrt2$ |
| 8 | 20 | $-6+5\sqrt2$ | $8-6\sqrt2$ |
| 8 | 21, 8 | $4-2\sqrt2$ | $8-6\sqrt2$ |
| 12 | 16, 4 | $-19+11\sqrt3$ | $14-8\sqrt3$ |
| 12 | 18, 10 | $-38+22\sqrt3$ | $14-8\sqrt3$ |
| 12 | 21 | $-5+3\sqrt3$ | $38-22\sqrt3$ |
| 12 | 26, 6 | $-24+14\sqrt3$ | $38-22\sqrt3$ |

The four checks `advance8_checked`, `wrap8_checked`, `advance12_checked`
and `wrap12_checked` evaluate `translationCoverOK` in the Lean kernel.
They take the literal concatenated disk words, test every prefix at both
endpoints of each closed piece and check its global translation.
Convexity gives validity throughout each piece. At $u=b$ the negative
branch returns to zero. Dividing by $L$ gives the fractional-part formula,
and $L>0$, $V\ne0$ give injectivity. The two irrationality assertions follow
from those of $\sqrt2,\sqrt3$.

The [earlier order-eight](../../TDCSG/Family/SplitChordEight.lean) and
[order-twelve](../../TDCSG/Family/SplitChordTwelve.lean) split chord results
give two positive displacements from different starting coordinates.
Here the signed branches start the rotation chart at $p^\ast$, exhibit its
normalized parametrization, and supply a fixed word list for the return.
A chosen word may visit the chart at an intermediate letter. No first-return
or strict interior claim is required.

## Reproducing the search

After building `TDCSG.Suspension.PartialSearch` run

```sh
printf 'import TDCSG.Suspension.PartialSearch\n#eval TDCSG.Suspension.Partial.Search.report\n' |
  lake env lean --stdin
```

[PartialSearch.lean](../../TDCSG/Suspension/PartialSearch.lean) intersects
each first domain with the inverse image of the second. It keeps translations
of positive domain length and tests shift pairs $(a,-b)$ with $a,b>0$.
The determinant of the two coefficient vectors must be nonzero, equivalent
to $a/b$ irrational in the quadratic field. For each shift the algorithm
starts at the requested left endpoint and repeatedly extends coverage
through touching or overlapping intervals until it reaches the requested
right endpoint or can progress no further. Each strict extension exhausts
at least one interval. The targets are $[0,b]$ and $[b,a+b]$.
The comparison routine `Lin.le` handles the two extra radicals in the
listed domains. The printed tuple $(A,B,C,D)$ means
$2a=A+B\sqrt m$, $2b=C+D\sqrt m$, for $m=2,3$ respectively.

| Rows per path | Inverses available | Order eight pairs | Order twelve pairs |
|---|---|---|---|
| 1 | no | 0 | 0 |
| 1 | yes | 0 | 0 |
| 1 or 2 | no | 2 | 2 |
| 1 or 2 | yes | 4 | 4 |

Without inverses the tuples are $(24,-16,-16,12)$ and $(8,-4,-16,12)$
at order eight, $(28,-16,-76,44)$ and $(132,-76,-76,44)$ at order twelve.
Adding inverses also gives the swapped pairs $(b,a)$.
These counts are exact-arithmetic experiments for the listed domains
and fixed left endpoint zero. The theorem depends only on the selected
word checks. Minimality for arbitrary disk words or other base points
remains open here. A further search could impose first return by testing
every proper prefix for intersection with the chosen half-open segment.
