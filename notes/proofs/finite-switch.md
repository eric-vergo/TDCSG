# Thirteen copies on a finite fivefold orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Start at zero and turn by fifths about $-1$ and $1$ in the two closed disks.
At $r_* = \sqrt{6-\sqrt5}$ the orbit contains **71 sites**. These suffice
for 17 copies of four labelled points each. **Exactly 13 copies** can
support every prescribed [switch walk](switch-synthesis.md) as a stable
menu. The difference comes from the directions seen from zero.

For a walk, choose an initial bit string and an ordering of two occurrences
of each coordinate. Read the string before each flip. The $2m$ readings may
repeat. A [stable table](../../TDCSG/Tensor/SwitchSynthesis.lean) requires
distinct sites, exactly those partition words among all admissible affine
cuts, and a strict witness through zero for each row. All these guarantees
persist on one open neighborhood of the labelled sites, with fixed witnesses.
Only the original placement must lie in the orbit.

| Requirement on the zero orbit | Largest $m$ at $r_*$ | Lean theorem |
|---|---:|---|
| $4m$ distinct labelled sites | 17 | `sites_at_iff` |
| Stable menu for every walk | 13 | `all_walks_iff` |
| Stable menu with $2m$ distinct rows | 13 | `stable_bound`, `menu`, `twice_walk` |

In each row, for every $m$ from three through the stated maximum, the
least radius is $r_*$. In fact `menu_iff` gives this threshold for **each**
walk at $3\le m\le13$, even with repeated rows. See
[FiniteSwitch](../../TDCSG/Tensor/FiniteSwitch.lean) and the
[downstream tests](../../scripts/tensor/FiniteSwitch.lean). The first radius
of an infinite orbit is larger, $\sqrt{3+\phi}$, with
$\phi=(1+\sqrt5)/2$ (`subcritical`).

## Counting the orbit

Use the centers and clockwise generators of
[Hearn, Kretschmer, Rokicki, Streeter and Vergo, p. 30](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2).
Write $\zeta=\exp(2\pi i/5)$. The two unit pentagons through zero have
vertices $\pm(1-\zeta^j)$. The nearest nonzero vertex of one to the
other center costs $|2-\zeta|=r_*$. Below this cost the nine vertices
form an invariant set. If $r<1$ the seed itself is fixed.

[FiniteSwitchOrbit](../../TDCSG/Tensor/FiniteSwitchOrbit.lean) checks
both bounds by closure under the two generators. Below $r_*$ the
certificate may discard a point at distance $r_*$ from the active
center. At equality it must account for its turn. The list `routes`
gives 35 valid words at equality. Negation exchanges centers, giving
the other 35 endpoints. Together with zero they form a closed list
under both generators. Each generator has fifth power the identity,
so the list is also closed under the inverses. The proof checks
distinctness in the basis $1,\zeta,\zeta^2,\zeta^3$ and injectivity of
the complex embedding. This proves `below` and `at_switch`. A separate
word reaches each site.

## Choosing the sites before the labels

The first 26 routes give points in the open right half-plane with
strictly increasing slope. The sign of
$\operatorname{Im}(\overline{x}y)$ compares two such slopes. Dividing
imaginary parts by $\operatorname{Im}\zeta>0$ reduces the test to signs
in $\mathbb Z[\phi]$. Take the first $2m$ directions and their negatives.
Assign the pairs by the two occurrences of each coordinate and use the
initial bits to label the endpoints. The [antipodal theorem](switch-synthesis.md)
gives the entire stable menu. Flipping all bits in order twice gives
the [common table](pattern-synthesis.md) of $2m$ distinct rows.

The [four-copy construction](../../TDCSG/Tensor/FiniteSwitchPlate.lean)
uses shorter words. The first four right-hand representatives are
$$
1-\zeta,\qquad 1-2\zeta^2+\zeta^3,\qquad
1-\zeta^2,\qquad 1-2\zeta^2+\zeta.
$$
Append their conjugates in reverse order. For five copies, prepend
$-(1-2\zeta^4+\zeta^3)$ and append its conjugate. The test `display`
checks all ten formulas, and `same_sites` verifies that any four-copy
walk uses the same sixteen physical sites. The [paired example](switch-plate.md)
compares the mechanical readings and erasure behavior of two labelings.

## Why fourteen fails

The same 26 slopes exhaust the open right half of this orbit
(`slope_mem`). Orient a centered witness so its linear form $ax+by$
has $b\ge0$, reversing all side flags if needed. For $x>0$, the
negative signs form a prefix in slope order. The prefix length is
one of $0,\dots,26$. It also determines the signs at every selected
left-hand point by negation. At vertical sites strictness forces
$b>0$ and the sign is the sign of $y$. A zero site precludes any
strict centered witness.

Two witnesses with the same prefix length therefore yield the same
partition word, regardless of the original labelling. This gives
`centered_bound`, at most 27 distinct words. Fourteen copies would
need 28 for the twice-in-order walk. The test `fourteen` checks this
failure alongside the existence of 56 distinct sites.

The obstruction uses the centered witnesses. The maximum for arbitrary
walks with freely translated strict witnesses remains open here. The
argument also leaves open which individual walks with repeated rows
fit at widths 14 through 17.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tensor.FiniteSwitch
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false scripts/tensor/FiniteSwitch.lean
```
