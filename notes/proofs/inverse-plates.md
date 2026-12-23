# Two patterns that occur once in fivefold orbits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The dark panels show [chart zero of a complete orbit](walls-star-model.md)
inside a circle of radius ten. The white panels show why the highlighted
sites can fit the closed disks in only one position. A copy means a
translation of the marked sites. Other sites may be present.

For $\zeta=e^{2\pi i/5}$, each integer label $a=(a_0,\ldots,a_4)$ with
$\sum_j a_j=0$ gives two coordinates,
$$
I(a)=\sum_j a_j\zeta^{2j},\qquad
p(a)=x+2P(a),\qquad P(a)=\sum_j a_j\zeta^j.
$$
Plot $I(a)$ if $p(a)$ belongs to the orbit of the seed $x$. At these
two radii the test is exactly membership in either disk. Colour records
which disks contain $p(a)$. The lettered markers identify the same labels
in both planes.

## One ordered pair

![A leftward arrow from zero to minus five in the internal chart corresponds to a span of ten between opposite physical tips.](../figures/physics/fivefold-pair.svg)

At $r=4$ and $x=5$, the label $(-4,1,1,1,1)$ displaces the internal
point by $-5$ and the physical point by $-10$. Only the two tips of the
union have this physical separation in that order. Thus $t$ and $t-5$
both belong to the full chart exactly when $t=0$
([InversePlate](../../scripts/plates/InversePlate.lean), `forced_tips` and `pair_iff`).

## A triangle whose pairs all recur

![Twelve dashed translates of one side surround the unique triangle. In the physical plane one vertex touches the left tip and two touch the right rim.](../figures/physics/fivefold-triangle.svg)

Take $r=(18+\varphi)/4$ and $x=-1-r$, with $\varphi=(1+\sqrt5)/2$.
The internal offsets $5\pm(\zeta^2-\zeta^3)$ correspond to physical
offsets $10\pm ih$, where $h^2=8+4\varphi$. If the first point is
$u+iv$, then $u\ge-1-r$. Averaging the right disk bounds gives
$(u+9)^2+v^2\le(8-r)^2$, forcing $u=-1-r$ and $v=0$.

The script proves the coordinates and the unique shift in `vertices`,
`forced_anchor` and `triangle_iff`. Yet **every occupied pair recurs
with bounded gaps** in this chart (`pairs_recur`). The
[three-site proof](walls-star-triangle.md) explains why no pair can
require this radius.

## What the replay checks

The Lean theorem `crop_images` identifies both lists of internal points,
as sets, with the exact circular crops. The [generator](../../scripts/plates/InversePlate.lean)
uses $|P(a)|\le6$ and Parseval’s identity to bound $\sum_j a_j^2\le54$.
It searches $-7$ through $7$ in four coordinates and fixes the fifth by
the zero sum. It tests squared distances in $\mathbb Z[\sqrt5]$ after
clearing denominators. Only drawing coordinates are rounded.

The following counts are executable checks. Each directed pair count
requires both endpoints in the crop.

| Seed | Sites | AB | AC | BC | ABC |
|---|---:|---:|---:|---:|---:|
| $5$ | 370 | 1 | — | — | — |
| $-1-r$ | 551 | 13 | 13 | 69 | 1 |

Run from the repository root. Replace `--check` with `--plate` to redraw
both SVGs. The check compares the files byte for byte.

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/InversePlate.lean --check
```
