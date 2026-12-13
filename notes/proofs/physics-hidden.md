# Two new centres can leave the exterior branch unchanged

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

**Result.** At every $r\ge\sqrt{3+\varphi}$, a simple walk along eight
Penrose rhomb edges has a final edge on which both new tests are redundant.
All 17 centres in the alternating list are distinct. Each of the last two
closed disks lies in the union of the first 15 open disks. Thus neither
new circle even touches the closure of the set on which all earlier
letters rotate.

The claim concerns the **all-active branch**, where every test selects the
strict exterior. The branch contains all points sufficiently far away by
`TDCSG.Exterior.active_at_infinity`. Other branches may see new cuts.
An [unbounded walk](physics-exterior.md) still produces infinitely many
visible cuts, since every strict record in centre norm exposes one.

## Replay

Let $\zeta=e^{2\pi i/5}$ and $v_j=2(1-\zeta)\zeta^j$. Use
[fan A](physics-rhombs.md) with the common vertex at zero, rescaled and
rotated so that its four radial tips are $v_0,v_1,v_2,v_3$.
The multiplier taking these vectors back to the rays in that note is
$(\varphi-1)\zeta$. Take seven consecutive perimeter edges and then
the edge to zero. Translate every entry in the table by $-1-(v_0+v_1)$,
so the first left centre is $-1$.

Read the rows downwards and run $a^u b^v$ on each row, where $a,b$ are
clockwise fifth-turns about $-1,+1$ on the strict exterior of their disks.
Each run tests the same transported centre throughout. Finish with one $a$
to test the endpoint.

| Left centre | $u$ | Right centre | $v$ |
|---|---:|---|---:|
| $v_0+v_1$ | 1 | $v_1+2$ | 4 |
| $v_1$ | 2 | $2\zeta$ | 1 |
| $v_1+v_2$ | 4 | $v_2+2\zeta$ | 4 |
| $v_2$ | 2 | $2\zeta^2$ | 1 |
| $v_2+v_3$ | 4 | $v_3+2\zeta^2$ | 4 |
| $v_3$ | 3 | $v_3+2$ | 1 |
| $v_3+v_0$ | 3 | $v_0+2\zeta^3$ | 4 |
| $v_0$ | 3 | $2$ | 4 |
| $0$ | 1 | | |

Compare the prefix through the $a^3$ in row eight with its extension by
$b^4a$. Every exponent is strictly between zero and five. The two new
centres, before translation, are $2$ and $0$.

## Why both disks are hidden

For a point at distance $t$ from the proposed centre, a prior centre at
distance $d$ and angular separation $\theta$ gives squared distance
$t^2+d^2-2td\cos\theta$. In a regular pentagon of directions the best
cosine is at least $4/5$. The formal proof maximizes the real projection
and compares it with the projections along the two neighbouring rays.

**Centre $0$.** Use $v_0,v_1,v_2,v_3$ and the shorter
$v_3+v_0=(\varphi-1)v_4$. These give five equally spaced rays with
$1.4<d<2.36$. The short vector has length below $1.47$, so its disk
covers $t\le 2/3$. For $2/3\le t\le 1.5$, the upper bound
$t^2+d^2-1.6td$ is below $3+\varphi$ at all four corners of the rectangle
and is convex in each variable separately. For $1.5\le t\le r$, use
$d<1.6t$ to get squared distance strictly below $t^2$.

**Centre $2$.** The earlier centre $v_1$ has distance $2(2-\varphi)<0.8$
from $2$, so its disk covers $t\le1.3$. For larger $t$, take the earlier
centres $v_0,v_0+v_1,v_1+2,2\zeta,v_3+2$. Their bearings from $2$ in
degrees are $-108,-36,18,126,162$. Each differs by at most $18$ degrees
from the corresponding regular direction $-108,-36,36,108,180$.
The best cosine exceeds $0.56$ and $2\le d\le2.36$.
For $1.3\le t\le2.14$, check $t^2+d^2-1.12td$ at the four corners as
above. For $2.14\le t\le r$, use $d<1.12t$.

## Lean statements

All names below are in `TDCSG.Five.Hidden`.

* [Hidden](../../TDCSG/Physics/Hidden.lean) proves `best_ray` and `covered`.
* [HiddenWalk](../../TDCSG/Physics/HiddenWalk.lean) proves `fan_similarity`
  and the distinctness certificate `simple`.
* [HiddenBridge](../../TDCSG/Physics/HiddenBridge.lean) proves
  `bridge_covered` using exact complex products and rational inequalities.
* [HiddenExterior](../../TDCSG/Physics/HiddenExterior.lean) checks the
  prefix images in cyclotomic coordinates with `trace`, `prefix_walls`,
  `last_tests` and `new_centres`. It proves `strict_cover`, `no_contact`
  and `no_new_cut` for the exterior generators.

The identification of fan A with a patch in an infinite Penrose tiling
uses the written pentagrid argument in the linked fan note.
