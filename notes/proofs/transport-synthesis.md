# Which records can two disk words carry?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Two fixed words can follow the golden length record with infinitely
many distinct returns **exactly at orders divisible by five**, if we
may choose the common radius. At a prescribed radius the test for a
particular pair reduces to four evaluations of word cost once we fix
the position of the return segment. Both results use every intermediate
disk test.

A second comparison concerns missing observations. At the three-quarter
resonance one unlocated deletion costs **five extra surviving readings**
for every substitution budget. Changing the starting phase and losing
a tick have quite different effects on these two records.

![Fivefold chord returns and the endpoint test for two fixed words](../figures/physics/transport.svg)

On the left, three disk words produce two lengths on the original
fivefold chord. The arrows join successive returns in phase coordinates.
On the right, two fixed words must translate by the displayed vectors.
The four endpoint costs test their legality along the whole track.
[Lean checks and figure source](../../scripts/plates/TransportPlate.lean)

## Which slopes occur?

Use equal orders $n>1$, centres $-1,1$, closed disks and signed letters
in chronological order. Fix an irrational $0<a<1$ and $x\in\mathbb R$.
At time $i$ choose the word $w_{b_i}$ by
$$
 b_i=\lfloor x+(i+1)a\rfloor-\lfloor x+ia\rfloor.
$$
A track must activate every letter of each chosen word and have infinitely
many distinct endpoints at word boundaries. These are selected returns.
No first-visit requirement is imposed.

**Theorem 1 (Lean).** Such a track exists for some radius and two fixed
words if and only if $a\in\mathbb Q(\zeta)$, where
$\zeta=\exp(-2\pi i/n)$. In the positive case one pair works for
every phase at all sufficiently large radii. Even the unchosen word
is then valid at every return site.

For necessity, [Sturmian rigidity](critical-sturmian.md) forces the
global actions to be translations by $v_0,v_1$ with $v_0\ne v_1$ and
$a=v_0/(v_0-v_1)$. Commutation follows from boundedness and repeated
interchanges. A nontrivial rotational part would give finite range.
This also explains why the raw centre choices fail, including the
model with different orders.

For sufficiency write $a=P/Q$ with $P,Q\in\mathbb Z[\zeta]$ and
$Q\ne0$. With $A,B$ the left and right clockwise turns, the word
$B^{-1},A$ translates globally by $D=2(\zeta-1)$. Conjugating a
translation by $A$ multiplies its vector by $\zeta$. Concatenation and
inversion add and negate vectors. Thus we can spell $PD$ and
$(P-Q)D$. Put $h=QD$. The two words send
$$
 z_i=\{x+ia\}h \quad\longmapsto\quad z_{i+1}
$$
on their respective branches. Here braces denote fractional part.
A repeated endpoint would make a nonzero integer multiple of $a$
integral. For each word take the larger of its costs at $0$ and $h$.
At the larger of the two bounds both words are valid on the whole
segment, by convexity. [SturmianRealization](../../TDCSG/CriticalRadius/SturmianRealization.lean)
proves `spell_shift`, `spell_pair`, `cost_le_iff`, `realization_iff`
and `tracks_iff`.

**Theorem 2 (Lean).** Fix the two words and $r\ge0$. A track exists
precisely when their global actions translate by $ah,(a-1)h$ for some
$h\ne0$ and some $c\in\mathbb C$ satisfies
$$
 \max\{C_0(c),C_0(m),C_1(m),C_1(c+h)\}\le r,
 \qquad m=c+(1-a)h .
$$
Here $C_b(y)$ is the largest pre-letter distance to the corresponding
centre along the unrestricted word starting at $y$, zero for the empty
word. Every such track has $z_i=c+\{x+ia\}h$. In particular, changing
the phase only requires moving the starting point along the same segment.

Indeed, $h=v_0-v_1$ and subtracting $\{x+ia\}h$ leaves a constant.
The two branches occupy $[0,1-a)$ and $[1-a,1)$ in phase units.
A single irrational orbit visits every open subinterval. Continuity
forces the costs at both ends of each branch, including both costs
at the seam. Conversely, each validity set is convex since each letter
tests a disk pulled back by an isometry. See
[`selectedCost_le_iff`, `tracks_iff_selectedCost` and `Tracks.rephase`](../../TDCSG/CriticalRadius/SturmianRealizationCost.lean).
The [minimum placement theorem](critical-sturmian-placement.md)
pulls those four tests back to a finite set of points. Its minimum
enclosing disk gives the optimal placement. A finite menu of feasible
word pairs has an algebraic minimum at every phase. Minimizing over
spellings of unrestricted length remains open.

The fivefold length-six flag at $x\in[0,1)$ uses $a=1/\varphi$,
where $\varphi$ is the golden ratio. Its field test gives the stated
divisibility criterion by `tracks_record_iff`. The pair constructed
here need not be the original return paths or have the same lengths.
Neither the first critical radius nor a Penrose tiling follows.

## What one lost tick costs

Use the [closed logistic flags](smoothing-drift-window.md) for orders
three and six, arc width $9/25$ turns, speed factor $3/4$ and zero
drift. Give each explanation an independent starting phase, a choice
of one deleted tick among $L>0$ and at most $t$ substitutions on the
$L-1$ surviving bits. Every turn still occurs.

**Theorem 3 (Lean).** The first sufficient nominal length is $8t+13$.
The intact experiment takes $8t+7$ observations. The damaged record
takes $8t+12$ observations.

At zero drift the sampled periods are four and eight. The closed
arc gives widths one or two and two or three, respectively. Write
$P_{n,u,b}(i)=[(i+b)\bmod n<u]$. The phases $9/10,19/10$ in tick
units give $P_{4,1,0}$ and $P_{8,2,1}$. Delete ticks 4 and 7,
respectively, counting from zero. The [hard pulse witness](walls-deleted-pulse.md)
then gives exactly $2t$ disagreements on $8t+11$ survivors. They
can be split between the two substitution budgets. Shortening the
record allows a later loss to move to the final nominal tick.

For the upper bound, the four-state suffix test checks $t=0,1$
over every width and phase. For $t\ge2$ there are $8t+12$ surviving
bits. At least one of the first three disjoint eight-bit blocks has
no change of clock alignment in its interior. On that block the two
fixed-phase pulses disagree at least twice. Remove the block. Both
periods divide eight, so each later loss moves back eight ticks and
the remaining data have the same form. Induction now forces more
than $2t$ disagreements in total. The finite checks use kernel
evaluation. See [`pulse_bound` and `lost_iff`](../../TDCSG/Smoothing/DeletedResonance.lean).

At three substitutions the comparison is especially close.

| Experiment | Nominal ticks | Observed bits |
| --- | ---: | ---: |
| Smooth three/six, intact, zero drift | 31 | 31 |
| Smooth three/six, one loss, zero drift | 37 | 36 |
| Hard orders three through eight, one loss, radius two | 38 | 37 |

At nominal length 37 the hard seven/eight pair can still collide.
The smooth pair already separates. The [transfer checks](../../scripts/critical-radius/SturmianRealizationTransfer.lean)
prove this is the only such positive length. At nonzero drift removing
an eight-bit block changes the later phases. Even with no loss the
thresholds at drifts $-8/225,8/175$ are 30 and 29, respectively.
[Keeping the accumulated phase change](smoothing-detuned-loss.md)
gives nominal thresholds of 37 and 34 with a loss. In the second
case the smooth pair separates while the hard bank still fails at
every length from 34 through 37.

## Arithmetic and the resources counted

**Field membership and degree.** For orders $m,n$ write
$P=\operatorname{lcm}(m,n)$ and $d=\varphi(P)$ with $\varphi$ here
Euler's totient. At fixed positive radius and $P\ge3$,
[endpoint packing](physics-finite-freedom.md) bounds the choices per
probe after $B$ signed power blocks by $O((B+1)^{d-2})$. Orders five
and twelve both have degree four. Only five admits the golden record
(`same_degree` in the transfer checks). Equal packing exponents can
therefore coexist with different attainable slopes.

Suppose $m,n\ge3$ and $P\in\{5,7,8,9,\ldots\}$. On an injective active frame
ray at the first radius $F$, let $T_k$ be the frame threshold and
$p_k$ the number of distinct centre words
of length $k+1$. A [repetition with equal initial slope](registered-synthesis.md#the-same-arithmetic-exponent-in-a-return)
within $Pp_k$ steps gives $1\le(F^2-T_k^2)(Pp_k)^{d-2}$.
The fixed-word criterion uses the two translations themselves.
Counting centre words alone leaves their displacements unknown.

Two other arithmetic tests observe different data. A
[closed doubling chain](physics-doubling-tensor.md) counts solutions
of $7d'=0$ using sixteen matrix entries on nine shared indices.
On the two abelian groups of order 49 the counts are 7 and 49.
The [graph bound](physics-torsion-graph.md) proves sixteen is minimal
even for the uniform average of the three projections.
For [twelfth-root character rows](holonomy-twelfth-carry.md)
one exact real reading $\Re\sum_{j\ge1}\chi(j)2^{-j}$ recovers all
indexed values up to one global conjugation. Zero values are allowed.
For inequivalent rows of positive levels $N,M$ in that alphabet,
[`reading_gap`](holonomy-reading-precision.md) gives separation at
least $H^{-2}$, where $H=\operatorname{lcm}(2^N-1,2^M-1)$.
For arbitrary characters the [norm bound](holonomy-reading-norm.md)
gives $H^{-d}$ for unequal readings, with $d$ the degree of their difference.
The [full trace theorem](holonomy-full-trace.md) identifies all such
ties up to global conjugation, for every rational setting in $(0,1)$.

A different comparison fixes the reference at level one. Among **all**
Dirichlet characters at levels 2 through 256, the least gap below the
reference is $1/(2^{251}-1)$ by `prime_reference_min`. The principal
character at 251 attains it. The [cap check](../../scripts/continuation/ReadingPrecision.lean)
also verifies that using the reciprocal $2^{251}-1$ as the exponent
costs exactly 1,504 entries among closed star chains. Only the exponent transfers.
At cap four [two nonprincipal rows](../../scripts/continuation/ReadingPrecisionControl.lean)
have gap $4/35$, below the best reference comparison $1/7$.
At a given level cap the sharp separation for arbitrary pairs remains
open in general. The gap can tend to zero as levels grow.

**One physical word.** For $k$ labelled probes and disjoint pools
of $D$ targets each, [simultaneous matching](registered-synthesis.md#how-many-targets-can-one-word-serve)
needs $D^k$ distinct joint outcomes. At orders $(8,8)$ take $k,D\ge1$
at positive radius. Place all sites in one correction class inside
the open ball of radius $1/10$ about zero. Require one common word of
at most $B$ blocks per assignment, preserving the spin coordinates of
every moving frame. Then $3D^k+4\le7^{B+1}$ and $25D\le(8B+7)^2$.
The first counts distinct assignments. The second varies one target.
Neither certifies a decoder.

The [thick clock](physics-thick-clock.md) shows why specifying the
observation matters. At left order four, right order two, radius two
and angular offset $-\pi/4$, swapping exterior ticks 2 and 3 needs
exactly seven blocks. It is a positional requirement. For a
[strict parked register](physics-parked-spin.md) with the same orders
and two marked sites, plane-identity words can negate a pair of parked
spin fibres, while a single negation is impossible. The sign theorem
controls all six fibres and the whole plane. It supplies no seven-block
budget for a combined task.

## Information lost in a fivefold crop

**Experimental evidence.** The [held-out comparison](walls-marker-holdout.md)
keeps the 191 training centres and adds two fixed ports. At depth 93
and crop radius 13 the retention budget rises from 10 to 11.
Conflicts fall from 78 to 38, but two conflicts are new and unmatched
rows rise from 141 to 211. All 1,069 full bare words differ.
In Lean, inclusion on each bank and the sum of the two charges
control matching. At fixed budget the extra ports can only remove
candidate labels. Moving the budget explains the new conflicts.

**Recovery.** On the 191 training rows the [reflected packing](physics-cross-cell.md)
reverses the surviving coordinates on one route. Both route amplitudes
are nonzero and their squared magnitudes sum to one. Each route is
injective. Their pooled images coincide, pairing row $i$ with
$190-i$. The crop checks are by byte replay. The exact circuit bounds
and constructions are in Lean. Reversing the packing reduces the
hidden-route dimension from nine to five. Supplying the route restores
nine. On the distinguished cell the reflection has eigenspace dimensions five
and four. Across the crop, 178 matches connect different erased cells.
A label can be copied coherently while preserving each packed basis
state only if the packed word determines the label.

**What rank alone detects.** For an isometric encoder, choose one
erased block and keep every logical reference index. Take **one pooled
set $U$** containing every survivor label compatible with any erased
word in the block and any reference index. The block has rank at most
$|U|$. At equal trace the [unhalved trace norm of the difference](physics-memory-tail.md)
is at least twice the target eigenvalue mass beyond $|U|$. Sharpness
for arbitrary positive semidefinite matrices of bounded rank is an
abstract result. A separate [qubit example](../../scripts/physics/MemoryTail.lean)
attains distance $1/2$ by an actual isometry with two survivor labels
and a target tail of $1/4$.

**Sharp error in the nine-row cell.** A pure erased state paired with
a maximally mixed reference can make the tail bound zero here.
Let $V$ encode isometrically into the nine-row cell and let $J$
reverse its rows. After encoding, apply the route isometry
$\sqrt p\,|0\rangle\otimes I+
\sqrt{1-p}\,|1\rangle\otimes J$ with $0<p<1$. The route stays in the
environment. Starting with a maximally entangled logical reference,
call the environment and reference marginal $D_V$. For $1\le K\le9$
[ReflectionCost.minimum](physics-reflection-cost.md) proves
$$
 \min_{V,\sigma}\|D_V-\sigma\otimes I_K/K\|_1
 =4\sqrt{p(1-p)}\,(K-5)_+/K,
$$
where $V$ ranges over isometric encoders into this cell and $\sigma$
over environment states. The [written proof](referee-report-realization-tail.md#nine-row-cell-calculation-in-writing)
pairs forced intersections of the code with the two eigenspaces of $J$.
The Lean proof measures in a basis adapted to these two signs.
Both arguments apply only to encoders supported on this cell.

## Verification

The [independent review](referee-report-transport-synthesis.md) records
the integrated checks and kernel replay commands for the
[163 library theorems](transport-roots.txt) and 11 script theorems.

The [realization checks](../../scripts/critical-radius/SturmianRealization.lean) include
both sides of the fivefold divisibility test, half the golden slope at
order ten, rephasing, and simultaneous legality at the seam.
The [transfer checks](../../scripts/critical-radius/SturmianRealizationTransfer.lean)
include both sides of the deletion threshold at budgets zero and 100.
Both scripts print the theorem axioms.

```sh
lake build TDCSG.CriticalRadius.SturmianRealizationCost TDCSG.Smoothing.DeletedResonance
lake env lean scripts/critical-radius/SturmianRealization.lean
lake env lean scripts/critical-radius/SturmianRealizationTransfer.lean
lake env lean --run scripts/plates/TransportPlate.lean --check
```
