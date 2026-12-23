# Two switches per coordinate

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Choose $m>0$ bits and an initial word $v$. List each coordinate twice,
in any order. Read the current word before each flip, including the flip
back to $v$. **Every such walk gives both an exact menu of affine cuts
on one prescribed orbit and a table of fivefold sensor readings.** Rows
may repeat. The two experiments share the bits and choose sites independently.

1. Choose any seed in the closed disk union at the fivefold necklace
   radius. On its orbit, $4m$ distinct labelled points realize precisely
   the partition words visited by the walk. Each row has a strict witness
   through the origin. The witnesses and the exact menu persist on one
   open neighborhood of placements.
2. At any radius at least that large, disclose a common internal exclusion
   with arbitrarily large holes. Choose $m$ distinct surviving sites with
   weight-zero labels. Occupancy on the [ordered seed packets](switch-table.md),
   complemented by $v$, reads the table in the specified order. Each
   reading holds throughout its packet.

[Lean](../../TDCSG/Tensor/SwitchSynthesis.lean) ·
`stable_antipodal` · `exists_orbit_walk` · `common_walk` ·
[Independent checks and kernel replay](referee-report-switch-synthesis.md)

For **$2m$ distinct rows**, the affine realization in 1 exists exactly
when *some enumeration* admits 2. For a fixed enumeration the
[sensor theorem](../../TDCSG/Walls/SwitchTable.lean) requires the stated
cyclic walk. Even containment of these distinct rows in any planar menu
forces such an enumeration. The [covering walk](cut-discrepancy.md)
has only $2m$ slots, so assigning one slot to each distinct word gives
a bijection. See `exists_walk_perm` and `installed_perm_iff`.

Two [checks](../../scripts/tensor/SwitchSynthesis.lean) show what is forgotten.
The list $00,11,10,01$ gives the same affine menu as $00,10,11,01$,
but its first edge changes two coordinates. Installation fails in that
order. With switches $0011$ starting at $11$, both experiments read
$11,01,11,10$. The affine menu excludes $00$ and records no multiplicity.

## From a walk to strict cuts

Write $e(j,a)$ for the position of occurrence $a\in\{0,1\}$ of bit $j$.
Occurrences can be labelled in either order. Each copy has two pairs
$a$, each with endpoints $c=0,1$. An admissible open half-plane selects
one endpoint of each pair. The word bit says whether the selected labels
disagree, allowing reversal of the designated side in each copy.

Take arbitrary points $p_i=(x_i,y_i)$ with $x_i>0$ and strictly increasing
$y_i/x_i$. In pair $(j,a)$ put label $c=a v_j$ at $p_{e(j,a)}$ and the
other at its negative. Choose $t$ below $y_k/x_k$ and above all
earlier slopes. The line $y=tx$ with the upper side selected reverses exactly
the first $k$ endpoint choices. Thus the partition word after $k$ flips
has a strict witness.

Conversely, direct each pair difference toward its initially selected
endpoint. Every admissible line gives nonzero projections on these
differences, even with excluded endpoints on the line. Dividing by
the positive horizontal component makes each projection affine in
the slope. Signs change at most once. Reversing all signs preserves
disagreement, so every partition word occurs on the walk.
[Ordered converse](../../TDCSG/Tensor/CutDiscrepancyGeometry.lean) ·
[Cover, §I, on homogeneous linear thresholds](https://isl.stanford.edu/~cover/papers/paper2.pdf)

Injectivity, positive horizontal components, strict slope order and the
chosen strict witnesses persist under independent small perturbations.
Taking $p_i=(1,i)/(2m+1)$ fits the template in the unit disk.
[Orbit density](../../TDCSG/Supercritical/FiveEndpoint.lean) then supplies
sites in this neighborhood. This leaves the cost in disk turns and the
achieved numerical margin open.

## A finite orbit suffices

There is a sharper statement if we may prescribe the seed as zero.
At $r_*=\sqrt{6-\sqrt5}$ the orbit has 71 points. Below $r_*$
it has at most nine. For $3\le m\le13$ this is the exact radius
for each prescribed walk, even when rows repeat. The construction
uses $2m$ distinct slopes and their opposite endpoints, with a
common set of sites for all walks of that width.

Counting sites alone allows $m=17$. Requiring all walks allows
exactly $m\le13$ for $m>0$ at $r_*$. Indeed, strict lines through
zero on any one placement give at most 27 distinct words, and
some walks have $2m$ distinct rows. The upper bound uses the
centered witness condition in `StableTable`. A separate question
allows an independent affine offset for every witness.
[Orbit and sharp bounds](finite-switch.md) ·
[Two groupings of the same sixteen sites](switch-plate.md)

## Which losses matter?

For a fixed tensor term $w$, the rank at partition $u$ is
$4^{d_H(w,u)}$, where $d_H$ counts unequal bits.
[Downstream](../../scripts/tensor/SwitchSynthesis.lean), `rank_test` checks
any predicate on this rank for all admissible lines using just one
representative per packet. In `physical_rank` choose one line per
packet, then any term and any set of surviving sensors. **If the packet
is hidden, its line's rank is recoverable from those bits for every
packet exactly when all sensors survive.** A lost column hides an
edge changing that bit alone. The two mismatch counts differ by one.
This holds even for repeated walks. An exclusion disclosed before
choosing sites permits a fresh installation.

A further test fixes $m=d+1$ and uses all prefixes of ones on $d$ bits
with one free bit. The [star table](star-table.md) has both realizations.
A single mechanical slope, tap list and column mask can supply all rows
with a phase chosen separately for each row exactly for $d\le2$
([Lean](../../TDCSG/Tiling/StarTable.lean), `mechanical_iff`).
For [known single-site erasure](star-capacity.md) the largest
logical dimension on the star is one through six sites and two at
every larger width. The [antipodal table](pattern-capacity.md)
has the same number of words and dimension $\lfloor m/2\rfloor$
for $m\ge2$. On four sites this gives a protected qubit for the
antipodal table and none for the star. At seven sites the star
itself first supports a qubit, although no mechanical word can
produce the table. These are properties of possible encoders on
the specified supports. A cut or sensor alone supplies no coherent
preparation. The [independent distance proof](referee-report-star.md)
shows that every star qubit correcting known singletons has distance
two. A loss of the free bit together with some prefix bit always
leaks logical information.

## Nine directions and transfer tests

The following comparisons use the linked results under their own hypotheses.
The proposed tests remain separate questions.

- **Symbolic reconstruction and cost (1, 2, 3).** [Arrival probes](joint-probe.md)
  distinguish fivefold arrivals of length at most $L$ at radius $5/2$
  with linear test depth. [Sensors](switch-table.md) count sites and
  [affine cuts](cut-discrepancy.md) count admissible partitions.
  Test the least internal crop size across switch orders. The arrival
  depth bound concerns a different radius and experiment.
- **Arithmetic dimension (9, 10).** On the [sevenfold path](cubic-itinerary.md)
  above $1.623576155884372$, every infinite subsequence of marks retains
  rational displacement dimension three. The square schedule is supplied.
  For [Mahler rows](mahler-distance.md), relative phase closure and the
  degree cap determine the minimum row distance for distinct chain messages.
  Under the stated stride hypotheses, known deletions $g$ and two
  replacement budgets $e,f$ allow universal agreement exactly for
  $g+e+f<d_{\min}$ by [the mixed recovery test](../../scripts/reviews/MenuReview.lean),
  `MenuReview.Rows.mixed_iff`. Test finite observation costs for detecting the
  third displacement direction. Infinite persistence supplies no such bound.
- **Resolution (7, 8).** For [three taps](mask-right.md) of magnitudes
  $1,1,\sqrt2$ spread over two or more locations, signal mass times uniform
  residual controls squared amplitude. The best constant is open.
  On the [logistic rim](rim-resolution.md), three observations at order
  seven and width $1/10000$ give exact separated-set sizes of 8 at
  tolerance $1/2$ and 1458 at $1/80000$ on the same layer. Test missed
  observations at fixed tolerance. A small residual and a missing
  observation describe different data.
- **Coherence (4, 11).** [Optimal even interval codes](pattern-rigidity.md)
  at $m=2k$, $k\ge2$, correct precisely losses of at most one site.
  For the fixed [golden triangular encoder](golden-bell.md) at length
  $n\ge24q-12$, $q\ge6$, the worst optimal singleton Bell failure lies
  between $1/(4q^4)$ and $1/q^4$. Test optimal codes on other switch
  supports at fixed width. A classical rank collision alone does not
  witness leakage of a logical qubit.
