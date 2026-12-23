# Linear internal crops for the common fivefold table

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For the ordered table on $2m$ fivefold seed packets, the internal
observation radius grows linearly with $m$. At fixed motion and
observation radius $r$ at or above the fivefold necklace radius, any
surviving closed internal ball of radius $C(r)m$ contains all $m$ sites.
They realize the same table as the golden returns and the rational control,
and support a reader of depth $d$ exactly when $2m\le 2^d$. Conversely,
for $m\ge 6$, any installation giving those entries even just on the seed
centers needs internal radius at least $(2m+1)/6$.

## Registered packets and observations

Write $s=1/[2(2m+1)]$ and put $x_i=2is$, so seed center $i$ is the
point $-x_i$ on the real axis. Column $j$ is one at the $m$ consecutive
indices $j<i\le j+m$. For
\[
  \eta=\frac{s}{48(r+1)}
\]
the table is valid throughout every closed seed disk of radius $2\eta$.
In particular a seed within $\eta$ of its center can be shifted by a
common physical offset of norm at most $\eta$. Each query sees exact
chart-zero occupation in the actual crop
$(\operatorname{sample}(z,0,r)\cap\overline B(c,N))\setminus E$.
Here $E$ is the disclosed common internal erasure and the entire closed
ball $\overline B(c,N)$ lies in $E^c$. If $E$ has arbitrarily large
holes, such a ball exists for the required $N$.
[`LinearCrop.add_mem_packet`](../../TDCSG/Walls/LinearCropGeometry.lean),
[`LinearCrop.exists_surviving_crop`](../../TDCSG/Walls/LinearCrop.lean)

The physical seed disks lie in the left observation disk and every
seed in them has infinite orbit, by the closed-sublevel criterion and
the fivefold infinitude theorem. The original physical packet radius
$s^2/[8(r+1)]$ fits inside $\eta$. The same sites therefore satisfy the
original `PatternSynthesis.Installed` predicate. The cropped reader
uses only these sites, so its bits agree with the full chart there.
The installed-table decoder gives the depth upper bound and the number
of leaves bounds the depth below. The existing fixed-site lower bound
on the seed centers also applies to these packets.
[`LinearCrop.valid_seed`](../../TDCSG/Walls/LinearCropGeometry.lean),
[`InstalledInCrop.installed` and `InstalledInCrop.depth_iff`](../../TDCSG/Walls/LinearCrop.lean),
[`Fixed.card_le`](../../TDCSG/Walls/AdaptiveRow.lean)

For $r=4$ and $m=196$, the enlarged physical packet radius is
$1/94\,320$ and the reader uses nine bits per path. The radius
$1/188\,640$ allows the same amount of common physical offset.
The certified lower bound on the internal crop radius here is
$131/2$ in the repository's internal units.

## The squared margin and rounding

For column $j$ set $a=(2j+1)s$ and $b=(2j+2m+1)s$ and aim at
\[
  p=1+\frac{a+b}{2}+\mathrm{i}\sqrt{r^2-((b-a)/2)^2}.
\]
The right disk test at offset $x_i$ has squared distance minus $r^2$
equal to $(x_i-a)(x_i-b)$. Each factor has magnitude at least $s$,
and their magnitudes sum to at least $b-a=2ms$. Thus the larger is
at least $ms$ and the product has magnitude at least $ms^2$.
The left disk has the factors $a+2-x_i$ and $b+2-x_i$. Both are
positive and at least $s$, and their difference is $2ms$.
This ensures the left disk cannot turn a miss into a hit.

For $m\ge1$, $ms\ge 1/6$ and $3\eta<1$. In distance units the squared
margin therefore tolerates a displacement of $3\eta$, since
$6(r+1)\eta=s/8<ms^2$. The seed displacement can use $2\eta$. The
remaining $\eta$ covers the discrepancy between $p$ and the actual
physical probe $2P(a_j)$ of a weight-zero label $a_j$. With $A>0$ from
uniform two-plane rounding, take
\[
  C(r)=\max\{1,288A(r+1)\}.
\]
At internal radius $C(r)m$ the rounding error is at most $A/[C(r)m]\le
\eta$, using $s\ge1/(6m)$. The same bound works at every internal
center. Each column is rounded independently. The table separates
columns, which guarantees the labels produce distinct internal sites.
[`StarMeter.rounding`](../../TDCSG/Walls/StarMeterCrop.lean),
[`LinearCrop.exists_crop_factor`](../../TDCSG/Walls/LinearCropGeometry.lean),
[`LinearCrop.install`](../../TDCSG/Walls/LinearCrop.lean)

## Lower bounds

Any deterministic reader for these registered physical seed disks
requires a common packet radius strictly less than $s$. At radius $s$
the first two closed disks meet at $-s$, where a single input would
need two outputs. Thus the achieved physical tolerance has the optimal
order in $m$ at fixed $r$.
[`LinearCrop.packet_radius_lt`](../../TDCSG/Walls/LinearCropLower.lean)

For the internal lower bound, consider the first five columns when
$m\ge6$. Each has a hit at $x_{j+1}$, a hit at $x_{j+m}$, and misses
at $x_j,x_{j+m+1}$. Any disk contributing a hit between the two
misses has its full horizontal slice strictly between them. The
two slice midpoints would be distance two apart if different disks
contributed the two hits, which is impossible in an offset span below
two. So both hits come from the same disk.

Write $q_j$ for the physical projection $2P(a_j)$. After subtracting
the chosen disk center, the real part of $q_j$ is the midpoint of the
slice, in $[ms,(m+10)s]$ for the first five columns. The slice half
width $h_j$ lies in $[(m-1)s,(m+1)s]$ and in $[0,1]$. Its height
satisfies $|\Im q_j|^2=r^2-h_j^2$. Two columns must use the same disk
and have the same vertical sign. Their real parts differ by at most
$10s$. Their heights differ by at most $2s$, since both absolute heights
are at least one and $h_j+h_k\le2$. The norm of their physical
difference is at most $12s$.

The two columns have distinct sites. For the corresponding difference
label $a_j-a_k$, the product of its physical and internal projection
norms is at least one. Its physical projection is half the difference
of the probes, and its internal projection has norm at most $2N$.
Hence $1\le12sN$. This argument applies to any crop center and allows
contacts at all hits.
[`GoldenPair.norm_product`](../../TDCSG/Walls/GoldenPairBasic.lean),
[`LinearCrop.crop_radius_ge_of_centers`](../../TDCSG/Walls/LinearCropLower.lean)

## Relation to the common table and scope

The construction uses the two-disk rotations of Hearn, Kretschmer,
Rokicki, Streeter and Vergo. The equality of the golden and rational
languages uses the existing Lean synthesis, independently of the
classical pattern-complexity theorem of Kamae and Zamboni. The golden
stride depends on $m$ and can be selected before the erasure is known.
The site list uses the disclosed surviving ball, and row entries
match both return-time experiments throughout the enlarged packets.
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950)
[Sequence entropy and the maximal pattern complexity of infinite words](https://doi.org/10.1017/S014338570200055X)
[`LinearCrop.common_table`](../../TDCSG/Walls/LinearCrop.lean)

The bounds give the order of the crop size for this particular table.
The best crop and packet constants remain undetermined, as does the
crop price for arbitrary readers that can realize a different table.
The proof provides an existential rounding constant, with no evaluated
numerical value for the sufficient crop radius at $r=4$.

The [public downstream checks](../../scripts/walls/LinearCrop.lean) exercise
the $392$-packet reader with an offset, the eight-read obstruction on
the same list, the crop and overlap lower bounds at radius four, and a
one-site installation at the necklace radius. The axiom checks report
`propext`, `Classical.choice` and `Quot.sound`. Replay with

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean scripts/walls/LinearCrop.lean
```
