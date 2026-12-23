# Eight projections of a fivefold wall

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The orbit of zero is countable. Yet one unit above the first infinite-orbit
radius $R=\sqrt{3+\varphi}$, every closed wall that breaks this orbit into
finite components has length at least **one quarter**. Length here means
one-dimensional Hausdorff measure. A wall removes vertices, and a surviving
path must avoid the wall at every step, including its starting point.

![Fourteen chord images in the two disks and a perpendicular projection of a shifted pair](../figures/tiling/precision-plate.svg)

## Reading the two disks

At radius $R$ the blue dots show points reached from zero by up to 24
signed turns. The [Lean script](../../scripts/plates/PrecisionPlate.lean) uses
integer coordinates in the basis $1,\zeta,\zeta^2,\zeta^3$ for
$\zeta=\exp(2\pi i/5)$. It tests disk membership before applying each
turn. The expansion yields 1,001 coordinate tuples. `PrecisionPlate.cloud_mem`
proves orbit membership for every depth.

The gold chord is $tE$ for $-1\le t\le1$, where $E=\zeta-\zeta^2$.
Read the [return words](../../TDCSG/Suspension/Itinerary.lean)
`AABAB`, `ababb` and `abaBAB` from left to right. Lowercase means a
clockwise fifth turn around $-1$ or $1$ respectively for `a` or `b`.
Capitals invert the turn.

For each prefix $u$, the drawing uses the **global** motion $g_u$,
applying every turn without a disk test. The endpoints come from
`site_eq`. Images can overlap and extend beyond the disks. The two
purple turns `AA` are legal throughout the chord by `inverse_left`.
The solid turquoise part of `aba` comes from the closure of the third branch
$3-2\varphi\le t\le1$ by `highlighted`. This highlights one certified
interval, without claiming maximality. At $t=-1$ the second letter fails
its disk test since $17-7\varphi>R^2$ (`outside_branch`). A line in the
picture does not assert orbit membership of all its points.

## A continuum of shifts from one orbit

Take $r>R$ and a family $S$ containing the seed of one infinite orbit.
Suppose a closed wall $D$ leaves only finite components on those orbits.
Every shift $|a|\le r-R$ must satisfy

$$
g_u(a+tE)\in D\qquad\text{for some prefix }u\text{ and }-1\le t\le1.
$$

Indeed, if all fourteen compact segments missed $D$, they would still
miss it for nearby shifts. The infinite orbit is dense in the central
disk. A nearby orbit point strictly inside that disk could follow the
[irrational return](line-safe.md) densely along its shifted chord,
contradicting finiteness. This is
[`closedBall_subset_badShifts`](../../TDCSG/Walls/WallLowerLocal.lean).
Closedness matters. Removing the countable orbit itself costs zero length
if one drops that requirement.

Put $e=E/|E|$ and shift by $a=is e$. The reading
$h_v(y)=\operatorname{Im}(g_v^{-1}(y)/e)$ recovers $s$ from any hit
$y=g_v(a+tE)$ and cannot increase distance. In the white panel $r=R+1$.
The nine rows sample $-1\le s\le1$. In the frame of `aba` the two images
have coordinates $(t|E|,s)$ and $((t+2)|E|,s)$ by `pair_frame`. They
meet at the central dot of each row. The red point illustrates a possible
hit at $s=1/2$. The covering statement permits a different prefix at
every height.

The table gives $g_u(z)=g_v(z+dE)$, so $h_v$ reads the same shift even
for the omitted words. The script checks the identity at $0,E$ in
integer coordinates and extends it by complex affinity
(`prefix_data`, `table`, `reduce_eq`).

| Representative $v$ | Additional prefix $u$ | Offset $d$ |
|---|---|---|
| Empty | `AABAB`, `ababb` | $2\varphi-2$ |
| Empty | `abaBAB` | $2\varphi-4$ |
| `aba` | `AA` | $2$ |
| `abaB` | `AAB` | $2$ |
| `abaBA` | `AABA` | $2$ |
| `A`, `a`, `ab`, `abab` | None | — |

Thus eight images $h_v(D)$ cover the shift interval (`height_cover`).
Each has length at most $\mathcal H^1(D)$ by `height_lipschitz`. Taking
the infimum over closed walls in the
[definition of cost](../../TDCSG/Walls/PrecisionSynthesis.lean) gives

$$
\operatorname{cost}(r,S)\ge \frac{2(r-R)}8.
$$

This is `eight_test_cost`, specialized to $S=\{0\}$ at $R+1$ in
`one_above`. It leaves the optimal coefficient open. The reduction uses
the entire wall. The [quadratic packing proof](wall-lower.md) counts
local pieces around different centers and requires its own overlap bound.

## Reproduction

From the repository root with `TDCSG` built, regenerate and check the
SVG with the following commands.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true --run scripts/plates/PrecisionPlate.lean --plate
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true --run scripts/plates/PrecisionPlate.lean --check
```

The check compares UTF-8 bytes. The printed axiom checks use only
`propext`, `Classical.choice` and `Quot.sound`. The renderer rounds the
fifth-root coordinates to eight decimal places before pixel placement.
The proof concerns the exact coordinates. Pixel rounding, label positions
and the illustrative red hit are outside the proof.
