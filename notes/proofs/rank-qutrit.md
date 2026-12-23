# A protected qutrit costs six rank reads

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Six bits cannot protect a qutrit and save a labelled rank read on
the same menu.** More generally, suppose $k\ge2$ logical dimensions
are protected against every disclosed singleton erasure on a register
of minimum width $m=2k$. Then at least $m$ reads are needed to identify
an unknown term of the crossing expansion. If the same placement
realizes a complete switch walk, $m$ reads suffice. The encoder at
minimum width supplies the matching lower bound. Even an
[incomplete menu](referee-report-line-rank.md) can attain it.
Every infinite orbit, allowing different orders and radii, supplies
a stable complete example on $4m$ distinct sites.

[Theorems](../../TDCSG/Tensor/RankQutrit.lean) ·
`Capacity.Encodes.read_lower`, `read_iff`, `qutrit_no_five`, `orbit_joint` ·
[Public checks](../../scripts/tensor/RankQutrit.lean)

## Two uses of one menu

An affine line selects one endpoint from each of two links per bit.
A bit records whether the two labels differ. The [code](capacity-synthesis.md)
has arbitrary complex amplitudes on realizable words, with one basis
vector per distinct word. The [rank observer](rank-gaps.md) chooses
labelled lines before learning the hidden summand $w$. A line with
word $a$ returns $4^{d(a,w)}$ for Hamming distance $d$. All $2^m$
summands are candidates, even when the code occupies few words.

The lower bound allows ties, missing words and repeated reads. One
[covering walk](../../TDCSG/Tensor/CutDiscrepancyGeometry.lean)
contains every realizable word, hence both the support and the probes.
The argument needs no promise that every intermediate word is realizable.

## Why equality forces alternating support

For $k\ge3$, write $X_x$ for the amplitude row at position $x$ of a
walk of $2m$ switches. Each bit switches twice. An occupied row means
$X_x\ne0$. Use the [finite recovery tests](../../TDCSG/Tiling/DistanceRecovery.lean)
for the erased matrix units, as in [Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13).

1. **No shortcuts.** [Optimal.active, local_bits and injective](../../TDCSG/Tensor/RankQutritSpacing.lean)
   first exclude fixed bits by deleting one and applying the [width bound](switch-code.md).
   Each side of each bit needs at least $k$ occupied rows by rank.
   Consequently mates are spaced at least $k$ apart. Call a forward
   interval of length $k$ tight. Its $k$ amplitude rows are independent.
   A repetition on a shorter arc forces length $2k$, and a nonadjacent
   pair differing in one bit forces length $2k-1$. Indeed the switches
   at indices $i<k$ with $i+k$ at least the arc length have no mate inside.
   Parity rules out an even length for one difference. In either case
   matching backwards forces consecutive tight intervals starting at
   $0,1$ after rotation.

   Two tight intervals starting at $i,i+1$ are impossible. If the first
   bit has only adjacent pairs, off-diagonal cancellation forces row
   $i+k+1$ empty, contradicting the second interval. Otherwise its
   nonlocal pair gives an arc of length $2k-1$ with that bit in the
   middle. The middle switch cannot be $i$ because the switch at $i+1$
   would have its mate outside. Thus the middle is $i+k$ and another
   run of $k-1$ tight intervals starts at $i+1$. Starting at zero and
   shifting twice forces a tight interval starting at $k$, whose mate
   is already zero.

2. **No adjacent occupation.** Group nonzero amplitude rows by complex
   line. In the [line budget](switch-code.md#counting-lines-of-amplitudes)
   each line costs its size plus the number followed by an empty row.
   At equality, [sharp_cost](../../TDCSG/Tensor/RankQutritTurns.lean)
   shows every cost is at most four and any cost above two requires
   both values of every bit on that line. Otherwise lower the offending
   cost and contradict the budget.

   Suppose both ends of a switch are occupied. The two off-diagonal
   outer products cancel because a scalar of rank at most two vanishes.
   Both ends of the opposite switch are occupied too. The line at the
   first switch contains the row after its mate. These two agree on the
   switched bit, so a third position is necessary. There can be only
   three, since every line has an occupied row followed by an empty one.
   The third lies inside the arc to the mate. Every bit must switch
   within that arc for the line to see both values. Each of the two
   arcs therefore has length at least $m$, hence exactly $m$.

   Two of the three positions have occupied successors. Sending each to
   the row after its mate gives distinct positions on that line, so one
   image also has an occupied successor. This gives two consecutive
   occupied edges, which we can number $0,1$. Their mates are $m,m+1$.
   Subtract the two side compressions. Only the outer products at rows
   $1,m+1$ remain. Their difference is scalar of rank at most two, so
   they coincide. Now rows $0,m+1,1,m+2$ lie on one line, impossible.
   See [equal_forms and isolated](../../TDCSG/Tensor/RankQutritSupport.lean).

3. **Complementary pairs.** At least $2k=m$ rows are occupied, so they
   alternate. Start at one. If any bit agreed there and half a cycle
   later, its two switches would lie in one half and one side would have
   at most $k-1$ occupied rows. Thus every even row has its complement
   opposite (`Optimal.paired`). The odd rows can vary.

## Why fewer reads collide

[RankGaps.paired_reads](../../TDCSG/Tensor/RankQutritReads.lean)
uses just the complement condition at even rows. Each bit switches
once per half. The same two bits switch between opposite pairs of
successive even rows, possibly in reverse order. At least one of the
two intervening odd rows must be queried, or those columns coincide
after normalization.

With fewer than $m$ queries, take a nonzero rational vector $v$ such
that $S_a(v)=\sum_j(-1)^{a_j}v_j$ vanishes on all queried words.
Write $u_j=\operatorname{sgn}(v_j)$. The error
$$
E_a=S_a(u)-2\operatorname{sgn}(S_a(v))
$$
is unchanged across a single switch if either endpoint has zero
score on $v$. Indeed the change in score is twice a signed coordinate.
So the queried odd row equates the errors of its even neighbors.
Complementation negates both errors, giving the same equality on the
opposite side. The error is constant on even rows and equals its own
negative. It therefore vanishes on even rows and all queried odd rows.
Now $u$ is a nonzero signed kernel vector. This contradicts
[the exact distance criterion](../../TDCSG/Tensor/RankGaps.lean).
The absolute distances matter here. For comparison [Lu and Ye](https://arxiv.org/abs/2012.00396)
study double resolution and coin weighing.

At $k=2$, three queries at width four would require all four two-bit
column signatures relative to the first read. The weights $+1,-1,-1,+1$
in signature order already give a collision (`four_cube`). This case
uses no support classification.

## Controls and scope

* `RankQutritCheck.same_orbit` uses the same bank of points twice.
  The order $0,4,5,3,4,1,0,2,5,1,3,2$ has twelve distinct rows with
  only local one-bit pairs. Rows $1,4,6,7,10$ separate all terms,
  excluding a qutrit. In the second order, $0,1,2,3,4,5,1,0,2,3,4,5$,
  row seven differs from every ordinary prefix and suffix. The qutrit
  still fits and the exact read cost is six.
* `repeated`, `no_fixed` and `qubit` test repeated words, arbitrary
  support and the small dimension. At [width five](referee-report-rank-code.md)
  four reads can coexist with a protected qubit. The equality hypothesis
  matters.
* [after_first_short](../../TDCSG/Tensor/RankGapsWalk.lean) and
  `all_but_last` give the same sharp cost if the last row alone is
  omitted. This supplies a test for the integer strip with few sites
  off one line. The rank and support proofs use no strip assumptions.

The theorem concerns labelled nonadaptive ranks and protection of the
binary word register. It leaves adaptive probes, coherent physical
preparation and classification of the complex amplitudes open.
A next test is the largest possible saving at odd width $2k+1$.

Rebuild with `lake build TDCSG` and run
`lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/tensor/RankQutrit.lean`.
All 22 axiom checks reported only `propext`, `Classical.choice` and `Quot.sound`.
