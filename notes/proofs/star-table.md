# Which stars can a mechanical word read?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A four-site experiment separates two ways of reading fivefold geometry.
Place four fixed sensors and move the seed among eight packets, or
place four groups of points on one orbit and vary a straight cut.
Both experiments can give the rows

$$
0000,\ 1000,\ 1100,\ 1110,\ 1111,\ 1101,\ 1001,\ 0001.
$$

No choice of four taps in a mechanical word gives all eight. This holds
even if each row has its own real phase, the taps come in any order,
and we can complement any fixed subset of columns. Three sites still
work, on an actual golden return path and on a periodic control.

## The table and its physical realizations

Put $m=d+1$. Start at zero and flip the columns in order
$$
0,1,\ldots,d-1,\ d,\ d-1,\ldots,1,0,\ d.
$$
The two occurrences of $d$ alternate with those of every other
column. No two other columns alternate. Joining alternating pairs of
columns therefore gives a star. Omit the terminal copy of the zero row.
For $0\le t\le d$ put $P_t=1^t0^{d-t}$. Rows $t$ and $2d+1-t$ are
$P_t0$ and $P_t1$. The first $d$ bits determine $t$, and the last
bit is free. Thus all $2m$ rows are distinct.
[State and injectivity](../../TDCSG/Tiling/StarTableBasic.lean)
[Switch order, row_index and range_row](../../TDCSG/Tiling/StarTable.lean)

At $R=2\sqrt{4-\sqrt5}$ choose any seed in the union of the two
closed disks. Its orbit contains $4m$ distinct points, four per
column. An affine line chooses one of two prescribed partitions in
each group, allowing a local exchange of sides. Among cuts giving
such partitions the exact menu is the star table. Each row has a
strict witness, and the menu and witnesses persist in an open
neighborhood of the placement. Separately, prescribe $r\ge R$ and
disclose an internal exclusion with arbitrarily large holes. There
are $m$ distinct surviving internal sites with weight-zero labels
that give the rows in order on the full registered packets, without
a mask. The two constructions share the table. They use different
sites and different probes.
[Stable realization](../../TDCSG/Tensor/SwitchSynthesis.lean)
[Chart packets](switch-table.md)
[Joint theorem common_star and four-site instance](../../scripts/tiling/StarTable.lean)

## A reversal test at the maximal count

For a slope $a$ and phase $x$, read a one at tap $i$ exactly when
$$
\lfloor x+(i+1)a\rfloor-\lfloor x+ia\rfloor=1.
$$
For $0\le a\le1$ this is the lower mechanical word. The obstruction
holds for this test at every real $a$. Translating the start by $s$
just changes $x$ to $x+sa$.

[Kamae and Zamboni](https://doi.org/10.1017/S014338570200055X)
measure maximal pattern complexity by counting the different
translated readings on a finite set of taps and maximizing over
the taps. Here we fix one list of $m$ taps and allow all real
phases. At most $2m$ rows occur. Each tap contributes at most
two floor boundaries modulo one, with the value at each boundary
taken from its right. The [Lean bound](../../TDCSG/Tiling/PatternSynthesisBasic.lean)
also allows repeated taps. Thus a proposed table of $2m$ distinct
readings must exhaust this phase language.

Fix two taps $i,j$ in one row. For the four numbers
$z=x+ka$, with $k=i,i+1,j,j+1$, let $\delta$ be the least
of the four positive gaps $\lfloor z\rfloor+1-z$.
Then $\lfloor-z-\delta\rfloor=-\lfloor z\rfloor-1$ for all
four numbers, including integer ties. At phase
$-x-(i+j+1)a-\delta$ each tap sees the other tap's two endpoints
in reverse order with this sign change. The floor differences
are exchanged. Consequently every two-column projection of a
maximal table must contain the reversal of each pair in it.
The [proofs exchange and reverse_pair](../../TDCSG/Tiling/StarTable.lean)
require no density assumption.

Take two prefix sites $j<k<d$. Their projection includes $10$
in $P_k0$ and never includes $01$. If both sites have the same
mask bit, reversal still fails. Hence the mask must be injective
on the $d$ prefix sites, forcing $d\le2$. Taking limits of words
cannot help. Projection to the taps is continuous and the finite
set of readings is closed. See `mask_injective`, `not_in_closure`
and the [permutation check](../../scripts/tiling/StarTable.lean).

## Sharpness

At three sites use taps $(0,4,2)$, mask $010$ and starts
$(0,8,3,1,4,2)$. Complement the middle reading at every start.
This gives $000,100,110,111,101,001$ on the
[golden path and slope $8/13$](sample-plate.md). All tap times
lie inside their shared sixteen-bit prefix. The middle complement
distinguishes the first two mask bits as required. The
[checks three_control and three_mask](../../scripts/tiling/StarTable.lean)
verify both the readings and the necessity of opposite polarities.
Theorems `small` and `mechanical_iff` include one and two sites.

The exact threshold applies to this star family. For general
switch walks the reversal test gives a necessary condition.
A next test is to search for a maximal table passing every
two-column reversal test after masking yet admitting no single
common slope and list of taps.
