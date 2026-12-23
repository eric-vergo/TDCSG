# What two occupation queries reveal

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Two adaptive questions determine parity on six translates of one
fivefold orbit. In a different experiment, two fixed questions can
identify a logical letter when both answers are positive. The first
readout always succeeds. The second can be inconclusive.

Both plates use the same [fivefold coordinates](walls-star-model.md).
For $\zeta=e^{2\pi i/5}$ and $a\in\mathbb Z^5$ with $\sum_j a_j=0$, put
$$
I(a)=\sum_j a_j\zeta^{2j},\qquad P(a)=\sum_j a_j\zeta^j.
$$
At physical offset $x$, a row of radius $t$ contains $I(a)$ exactly when
$2P(a)-x\in K_t$. For all radii here, $K_t$ is the union of the two
closed disks of radius $t$ centered at $-1,1$. The dark panels show the
complete part of each row with $|I(a)|\le 9$.

## Reading parity

![Six translated crops with the three probes, a parity decision tree and the horizontal disk slices for each probe.](../figures/physics/window-adaptive.svg)

Take $t=\sqrt{17/2}$ and translate chart zero of the zero-seed orbit by
$I(k_i d)$, where $d=(-16,13,-5,-5,13)$ and $k=(-2,0,2,4,5,6)$.
The six physical offsets are $x_i=k_i(18\sqrt5-40)$. In increasing
order they give the following answers at the marked sites.

| Probe | Label $a$ | Hits on inputs $0,\ldots,5$ |
|---|---|---|
| A | $(1,-1,2,-2,0)$ | 011100 |
| B | $(-2,4,-3,1,0)$ | 001000 |
| C | $(-1,1,1,-3,2)$ | 000001 |

Ask A. If A hits, a hit at B means even. If A misses, a miss at C
means even. Reading all three sites in advance also works.

The bars show the horizontal slices of the two disks in offset
coordinates. Corresponding endpoints differ by two. The six offsets
span less than two, so each site can switch at most twice. Even a
pair of sites anywhere in the internal plane misses at least one
of the five parity changes. See the [general lower bound](walls-adaptive-readout.md)
and `marked`, `tree`, `collision` in the [generator](../../scripts/plates/WindowPlate.lean).

## Detecting a logical letter

![At offset 4.5 the origin is occupied in both alternatives and site 5 only in the second. The white panels show one contact point and a lens containing a disk of radius one half.](../figures/physics/window-joint.svg)

Use the [swapped code](physics-two-sites.md) with $t_0=4$ and $t_1=5$.
The label $(4,-1,-1,-1,-1)$ places internal site $5$ at physical input
$10$ (`displacement`). Probe $0$ and $5$ on **one row** without reading
the radius sector. Each site alone has the same hit probability on
both logical basis states (`single_site`).

Once the origin is occupied, the code restricts the offset to $K_4$
for either letter. This restriction matters. At $x=11/2$, the radius-five
row contains both sites, but that offset lies outside the allowed
support (`outside_support`). At the illustrated $x=9/2$, the two rows
give answers $10$ and $11$ (`example_bits`). This is a representative
offset. The probabilities use area over all offsets.

With $M=|K_4|+|K_5|$, the joint hit probability on letter $k$ is
$$
J_k=\frac{|K_4\cap(10-K_{t_k})|}{M}
=\frac{|\overline B(1,4)\cap\overline B(9,t_k)|}{M}.
$$
Only the two facing disks can meet (`facing`, `joint_disks`).
At radius four they touch at $5$, a point of area zero. At radius
five their intersection contains $\overline B(9/2,1/2)$. Since
$M\le 82\pi$, we get $J_0=0$ and $J_1\ge 1/328$.
A joint hit identifies letter one with zero probability of a false
positive. Failure of the joint test is possible for either letter.
See `tangent`, `lens`, `gap`, `can_miss` and the
[operator calculation](../../TDCSG/Physics/TwoSitesBasic.lean).

## Exact tests and replay

The [Lean script](../../scripts/plates/WindowPlate.lean) proves that the
enumerated labels project onto the exact circular crops (`first_image`,
`second_image`). It searches the first four coordinates in $[-5,5]$
or $[-6,6]$ respectively, fixing the fifth by the zero sum.
Parseval gives $\sum_j a_j^2\le 43$ in both searches (`energy_bound`).
The disk tests use $\mathbb Z[\sqrt5]$. Only drawing coordinates are rounded.

The executable checks the six counts $173,177,173,178,165,167$, all
18 probe answers and six decisions, then the two counts $298,441$,
nesting and the marked bits. It checks every list for repeated labels.
Replace `--check` with `--plate` to redraw both SVGs.

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/WindowPlate.lean --check
```
