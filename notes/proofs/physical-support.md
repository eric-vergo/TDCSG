# Eight support rows in one physical orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For **every** pair of orders $m,n\ge3$, a common radius $r\ge680$
suffices to read the eight support rows of the nine-qubit repeated
parity encoder. This includes crystallographic and mixed orders.
Both the nine distinct addresses and the eight distinct shifts belong
to $O=\operatorname{orbit}(m,n,r,r,0)$ in the physical plane.

With $c\ge1$ copies per bit, write $j=(k,l)$ for an address index with
$0\le k<3$ and $0\le l<c$. There are addresses $u_j$ and shifts $x_p$
indexed by three-bit strings $p$ such that
$$
 u_j-x_p\in O \quad\Longleftrightarrow\quad p_k=1.
$$
It suffices that $c\le(a+1)^2$ and $r\ge520+160a$ for a nonnegative
integer $a$. Take $a=1$ for three copies, or $a=3$ for up to sixteen
copies at radius $1000$. Taking $a=\lfloor\sqrt c\rfloor$ gives the
sufficient bound $r\ge520+160\sqrt c$. These bounds do not establish optimal radii.

See [`Realizes`, `exists_realization`, `nine` and `sqrt_copies`](../../TDCSG/Tiling/PhysicalSupport.lean)
in `TDCSG.Tiling.PhysicalSupport`.

## Why the same bounds work for all orders

[Local translations](../../TDCSG/Supercritical/Translations.lean)
give two steps $v,\zeta v$ of length at most eight, with $v\ne0$ and
$\zeta=\exp(-2\pi i/\operatorname{lcm}(m,n))$. They form a real basis
because $\zeta$ is nonreal. Rounding both coordinates costs at most
eight in norm. Each step preserves orbit membership at starting
points of norm at most $r-20$. The [bounded steps lemma](../../TDCSG/CriticalRadius/QuarticTracksRound.lean)
allows for the sum of the two step lengths, at most sixteen. Hence
every point in the integer span of norm at most $r-36$ belongs to $O$.
All of $O$ lies within radius $r+1$. See
[`grid` and `norm_le`](../../TDCSG/Tiling/PhysicalSupportLattice.lean).

In units of $r/10$, use the ideal addresses $-8,8i,-8i$ and these shifts.

| Bits | 000 | 100 | 010 | 001 | 110 | 101 | 011 | 111 |
|---|---|---|---|---|---|---|---|---|
| Shift | $8$ | $-8$ | $8i$ | $-8i$ | $-5+5i$ | $-5-5i$ | $4$ | $0$ |

A hit has ideal norm at most $0.9r$ and a miss at least $1.1r$.
Round all points into the integer span. Add distinct offsets to
the copies of each address using coefficient pairs from
$\{0,\ldots,a\}^2$. The total change in a difference is at most
$16+16a$. The radius bound places all hits, addresses and shifts
inside the guaranteed lattice region and all misses beyond $r+1$.
Distinct bit classes are separated by their readings.
See [`positions`](../../TDCSG/Tiling/PhysicalSupportGeometry.lean).

## What changes when the radius stays fixed?

Fix $m,n\ge3$ and $r\ge680$. Put $L=\operatorname{lcm}(m,n)$.
The [original disk group theorem](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=3)
uses the combined order to distinguish the pairs admitting an infinite
group at some radius. Here we fix the radius and ask whether the
orbit can realize the same prescribed readings on ever larger lists
of sites. The following conditions are equivalent.

1. $L\notin\{1,2,3,4,6\}$.
2. For every positive copy count $c$, some addresses and shifts
   realize the eight rows. Both lists may depend on $c$.
3. There are eight fixed shifts and one injective address list
   $u:\{0,1,2\}\times\mathbb N\to O$ such that **every** positive
   finite prefix $0\le l<c$ realizes the eight rows using those shifts.

See [`all_copies_iff` and `prefixes_iff`](../../TDCSG/Tiling/PhysicalSupportFixed.lean).
For example, orders $(3,6)$ support three copies at radius $680$
but have a finite limit at that radius. Orders $(3,4)$ and $(5,5)$
allow all finite prefixes there. The [distance](../../TDCSG/Tiling/TripleCode.lean)
of the supplied finite encoder remains three for every $c\ge3$.
These statements concern a sequence of finite registers.

**Finite side.** In the crystallographic cases the
[disk group is finite](../../TDCSG/Finiteness.lean). Each distinct
address requires a different group element sending zero to that address,
so $3c\le |G|$ by `Realizes.card_le`. The bound applies even when both
lists may vary with the count.

**Unbounded side.** Add $\zeta^2v$ to the two available steps. Write
$\tau=2\cos(2\pi/L)$. For $L=5$ its irrationality follows from Niven's
theorem, and for $L\ge7$ it is part of
[`translations_twentyNine_of_seven_le`](../../TDCSG/CriticalRadius/Nonempty.lean).
The identity $\tau\zeta v=v+\zeta^2v$ puts all offsets
$$
 d_l=\{l\tau\}\,\zeta v,\qquad l=0,1,2,\ldots
$$
in the integer span of the three steps. Here braces mean fractional
part. The offsets are distinct by irrationality and have norm at most
eight. The third step increases the inner margin to $20+24=44$.
Two roundings and one offset cost at most $8+8+8=24$.
Thus $0.9r+24+44\le r$ and $1.1r-24>r+1$ throughout the stated range.
The construction fixes the shifts before restricting to any finite
prefix. See [`infinite_offsets`](../../TDCSG/Tiling/PhysicalSupportLattice.lean)
and [`positions_of_offsets`](../../TDCSG/Tiling/PhysicalSupportGeometry.lean).

**Spacing control.** Distinct addresses may be arbitrarily close.
Fix any $\delta>0$ and require just the copies of the first bit to be
pairwise at distance at least $\delta$. For every fixed $r\ge1$,
[`spacing_bound`](../../TDCSG/Tiling/PhysicalSupportFixed.lean) gives a
finite bound on $c$ independent of the orders. A finite cover of the
closed ball of radius $r+1$ by open balls of radius $\delta/2$ suffices,
since each such ball can contain at most one of these copies.

## Selection matters

For $c\ge2$ a further shift in $O$ gives a row with zero amplitude
in both columns. Indeed two distinct addresses $u,v\in O$ must
disagree on some shift in $O$. If they always agreed, the set of
$z\in O$ with $u-z\in O$ would contain zero and be preserved under
both $z\mapsto u-z$ and $z\mapsto v-z$. Their composition would put
every nonnegative integer multiple of $v-u$ in a bounded set.
Apply this to two copies of one bit.
See [`distinguish` and `Realizes.outside_support`](../../TDCSG/Tiling/PhysicalSupport.lean).

The [independent comparison](referee-report-physical-support.md)
also tests a bad assignment of shifts. Assign zero to the all-false
row and no address in the orbit can realize it. The existence result
lets us choose the shifts together with the addresses.

The comparison with the [fivefold chart](one-chart-code.md) concerns
the same [encoder](../../TDCSG/Tiling/TripleCodeBasic.lean). Here
the observer tests physical differences for orbit membership.
There is no claim that one disk word translates all the addresses,
or that the dynamics choose the rows, amplitudes or decoder.
For positive $c$ the [distance](../../TDCSG/Tiling/TripleCode.lean) of that supplied
encoder is $\min(c,3)$. Seeing the eight selected nine-site rows alone
does not distinguish crystallographic from noncrystallographic orders.

[Li and Boyle](https://arxiv.org/pdf/2311.13040#page=2) study how a
tiling hides logical information from a spatial region and allows
recovery from its complement. To make that comparison here, one must
specify actual tile sites and a spatial loss. In the orbit model an
erasure that removes all sites reading one on a selected shift
destroys an entire class whenever it is nonempty.
[Loss criterion](../../scripts/reviews/PhysicalSupportReview.lean)

[Downstream checks](../../scripts/tiling/PhysicalSupport.lean) use
`import TDCSG.Tiling`. Run `lake build TDCSG.Tiling` and
`lake env lean scripts/tiling/PhysicalSupport.lean`.
