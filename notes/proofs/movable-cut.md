# Sixteen copies for every walk, seventeen for a retracing walk

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Start at zero with two closed disks centered at $-1,1$ and clockwise fifth
turns as in [Hearn et al., p. 30](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2).
At $r_* = \sqrt{6-\sqrt5}$ the [orbit](finite-switch.md) consists of
zero and 35 antipodal pairs. Moving each cutting line independently raises
the largest width supporting **every** double occurrence walk from 13
to 16. At width 17 the choice of walk matters.

| Requirement at $r_*$ | Maximum copies | Lean result |
|---|---:|---|
| Every walk with witnesses through zero | 13 | `all_walks_iff` |
| Every walk with movable witnesses | 16 | `movable_all_walks_iff` |
| Some walk with movable witnesses | 17 | `movable_some_walk_iff` |

Start from a binary word of length $m$, flip each bit twice in a
prescribed order and record the $2m$ words just before the flips.
Each bit has four labelled sites arranged in two links. A cut must
separate the endpoints of every link. The relative choices of positive
endpoints in the two links of a bit specify its value. Reversing both
choices preserves that bit. Repeated rows can share a witness.

[MovableTable](../../TDCSG/Tensor/MovableCutSweep.lean) requires distinct
sites, exactly the listed words among **all** admissible affine cuts and
one fixed strict witness per row throughout one open neighborhood. Sites
may move independently there. Only the initial placement must belong to
the orbit. We supply the links and their grouping into copies. The orbit
alone need not select them.

## A certificate independent of the labels

Take $n=2m$ ordered links $(p_i,q_i)$ with $\Re p_i>\Re q_i$.
At gap $k$, require the strict side
$$
\Im z + a_k\Re z > h_k
$$
to contain $q_i$ for $i<k$ and $p_i$ for $i\ge k$, with the remaining
endpoints strictly below. The gap at zero distinguishes the two initial
sides. Gap $j$ distinguishes endpoints on the same initial side with
indices $i<j$. Thus all sites are distinct. After the last exchange the
initial partition returns with the sides reversed.

Put $d_i=p_i-q_i$. The gap at $j$ shows
$$
\frac{\Im d_i}{\Re d_i} < -a_j < \frac{\Im d_j}{\Re d_j}
\qquad(i<j).
$$
Under any admissible affine cut each link has a strict projection order,
even if one endpoint lies on the boundary. After division by $\Re d_i$,
the projection difference is affine in the displayed slope. Its sign can
change at most once in this list. Up to a global reversal, every partition
therefore occurs at a listed gap
([realizable_mem_walk](../../TDCSG/Tensor/CutDiscrepancyGeometry.lean)).
All certificate inequalities are strict and finite in number. They persist
on an open set. The theorem `Sweep.movable` assigns links to occurrences
and labels their endpoints for any initial word. `Sweep.take` retains
the certificate on each prefix. Neither theorem depends on the disk order.

For the [32 links](../../TDCSG/Tensor/MovableCutPlate.lean), use the
zero-based [route indices](../../TDCSG/Tensor/FiniteSwitchOrbit.lean).
Each entry $(i,j)$ of `links` means the endpoint of route $i$ paired with
the **negative** of the endpoint of route $j$. The omissions are zero,
routes 31, 32 and 33, and the negatives of routes 0, 1 and 34.
For $\zeta=\exp(2\pi i/5)$ read each integer triple $(a,b,c)$ of
`lines` as $2a\Re z + b\Im z/\Im\zeta > c$. The first line has
$(3,1,-2)$ and the last $(-3,2,0)$. Theorem `sweep` verifies all
$32\cdot64$ sides by exact signs in $\mathbb Z[(1+\sqrt5)/2]$.
The search used candidate half-planes on the full orbit, keeping paths
that exchanged two previously unused endpoints per step after omissions.
Only the resulting finite certificate enters the proof.

For each prescribed walk of width 3 through 16, $r_*$ is the least
possible radius. Below it at most nine sites are available. At and above
it the same placement works by orbit monotonicity
([`movable_menu_iff`](../../TDCSG/Tensor/MovableCut.lean)).

## Why 34 different words fail

Suppose $2m$ distinct words have witnesses. Two sites with identical
side histories must belong to different links. Deleting one such link
preserves enough information to reconstruct its side choices from the
other. The remaining $2m-1$ link directions give at most $2m-1$ sign
patterns modulo global complement, by the same slope argument in a
frame aligned with one witness. This contradicts distinctness.
See [exists_separating_cut_of_full_menu](../../TDCSG/Tensor/MovableCutBoundHistory.lean).

At width 17 any witness selects 34 of 68 sites. Move its threshold into
the strict gap on those sites and orient the cut to make the threshold
nonnegative. Its open positive side contains 34 chosen sites. Their
negatives give 34 disjoint orbit sites. Let $u$ be route 29 and put
$\phi=(1+\sqrt5)/2$. On the ray of $u$ the four route indices
$29,9,28,27$ have [multipliers](../../TDCSG/Tensor/MovableCutBoundRay.lean)
$1,2\phi,\phi^3,2\phi^2$. If the threshold were at least
$2\phi$ times the absolute projection of $u$, the 68 sites just counted
would miss $0,\pm u,\pm2\phi u$, leaving only 66 available. Thus the
outer three sites on each ray agree in every cut. At most one of each
triple can be chosen. Four omissions exceed the allowance of three.

This [bound](../../TDCSG/Tensor/MovableCutBound.lean) requires only
realization on distinct sites. It applies even without stability or
exactness. For any injective table, `movable_distinct_iff` gives the
full criterion at this radius. The width is at most 16 and the rows can
be permuted into one double occurrence walk.

## Seventeen by retracing

The [second certificate](../../TDCSG/Tensor/MovableCutRetrace.lean)
omits zero, route 24 and the negative of route 34. In cyclic order
beginning at gap 25, flip the 17 bits in increasing order and then in
decreasing order. Only the 18 gaps $25,\ldots,33,0,\ldots,8$ need
witnesses. Every other word occurs at one of these gaps.
`Retrace.rows` counts exactly 18 distinct words. This time the
certificate checks the order of all 34 link differences separately.
Their strict order, injectivity and the 18 strict tests persist together
([`movable_of_order`](../../TDCSG/Tensor/MovableCutSparse.lean)).
Thus `Retrace.seventeen` works for any initial word.

The maximum number of distinct words in a stable walk at width 17
remains open here between 18 and 33 inclusive. A useful next test is to
allow several shorter retraced segments and count which gaps their
repeated rows can cover. It also remains open how much of the increase
over 13 requires independently placed lines instead of lines through
one common point away from zero.

[Paired plate](movable-plate.md) · [Independent review](referee-report-movable-cut.md)

## Reproduction

The [downstream tests](../../scripts/tensor/MovableCut.lean) compare centered
and movable witnesses on 16 copies, check the common bank and the
radius obstruction, and contrast the failed 34-word table with the
18-word example on 17 copies.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tensor.MovableCut
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/tensor/MovableCut.lean
```
