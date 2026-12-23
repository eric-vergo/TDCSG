# Independent review of collective memory and golden registration

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The registration theorem checks five arithmetic traces. Its local decoding
criterion and disk discrepancy bound have separate written proofs. The
collective memory upper bound is conditional on finite interpolation.
The construction works for actual common disk words at positive radius
with freely chosen distinct orbits. The alternative block construction
works within a chosen infinite orbit and allows arbitrary common phases
on its permutation entries. [Registration](walls-golden-registration.md) ·
[Collective memory](physics-collective-memory.md)

## Registered cuts

Reducing $\varphi$ to three sends $\tau$ to two, so the half residues
of the five projections form an affine progression modulo five. A
nonzero increment uses every residue. When the adjacent residues agree,
solving for the real and imaginary parts divides by
$\zeta-\zeta^{-1}$, an associate of $1-\zeta$. The common residue condition
makes the numerator divisible by this denominator. The Lean construction
instead solves for integral label coefficients. The same trace equation
with residue zero tests a lattice hit on a prescribed layer. My separate
client excluded a boundary hit for a shift of residue one, and confirmed
that some shift is available with all residues but fails when residue
three is removed. [Trace arithmetic](../../TDCSG/Walls/GoldenRegistration.lean)

Tangential shifts preserving the residue put the chosen reading in the
relative interior of an edge. The remaining edges and corners are then
separated using compactness and the internal gap estimate for full source
patches. In the necessity argument a small target edge is inside the
source. A finite patch with no coincident support is constant on a short
transverse segment crossing that edge. At a singular line, tangential
density permits avoiding endpoints and every transverse test, so a shared
line still requires a matching sign where the marker supplies the cut.
For prescribed registrations an overlay needs positive-area overlap to
recover the fine residue, and its tested facet needs to be visible in the
source interior. Uniform open or closed sources can use opposite facets
of a parallel support to control a tie. A directional source imposes its
own sign. An individual parallel source with arbitrary boundary data can
supply extra information.

For the discrepancy, the quadratic norm separates the distinct physical
normal projections by order $H$ inside an internal strip of width $1/H$.
Within one projection the bounded star coordinate gives order-one spacing.
Summing disk-annulus chord lengths then costs
$O(1+L/H+\sqrt{LA}+LA/H)$ at rim thickness $A$. This estimate treats
points exactly on a cut as well. In the smoothed terms, choosing
$A=H(H/L)^{1/8}$ gives a geometric band cost from the rim. The number of
nonzero dual modes is $O((H/A)^2)$, and the disk Fourier estimate gives
another geometric cost $O(pL(H/L)^{1/4})$ for $p$ cuts. The final remainder
costs $O(pL)$. This verifies the uniform $O((1+s)/L)$ normalized discrepancy
for a circular crop at patch radius $s$, with fixed arithmetic normals.
The line-supported examples attain order $pL$ for this class of counting
functions.

My independent breadth-first search rotated the displacement from each
physical center directly and used exact quadratic signs for disk tests.
I evaluated the target and marker by their projected support inequalities.
It reproduced all six rows. The observed depths at excess squared radius
$1/100$ give $1,0,1$ errors at 67 and $0,0,0$ at 134. These are best-table
scores on the same photographed crop used for training. The complete
limiting tiling and the held-out accuracy of a fixed table are separate
questions. The data use supplied exterior limit markings.
[Orbit replay](../../scripts/walls/GoldenRegistration.lean)

## Collective motion, erasures and local faults

A pair of physically admissible errors with the same erasure flag can
have up to $s+2t$ affected slots in its relative test. Splitting the
unflagged part between the two errors gives the matrix units required for
the converse. The norm-one interpolation operators converge on finite
basis vectors to support and sign tests. Inclusion-exclusion resolves
exact support and the finite sign average resolves parity within that
support. The positive scalar projection of the code onto a sector then
has the original logical dimension. For every erased matrix unit, the
surviving event is the intersection of the two reinsertion events. This
intersection is a finite union of survivor profiles even if reinsertion
restores a missing letter. The two independent rank inequalities apply
to the same projected code and cancel the two positive marginal ranks.
A fresh client shows that two erased two-level factors with a trivial
remainder admit no nonzero two-dimensional code. It also rejects the
finite interpolation premise on an exhaustive two-point probe.
[Sector](../../TDCSG/Physics/CollectiveMemorySector.lean) ·
[Two-cut rank bound](../../TDCSG/Physics/CollectiveMemorySingleton.lean)

In the distinct-orbit construction the erased value and its disappearance
are separate parts of the syndrome. The identity tests their combined
weight, and a word moving just that letter isolates its vanished weight.
For more affected slots, the Hamming separation kills the cross terms
before the convex grouping balances diagonal features. The factorial
estimate supplies the stated uniform lower bound. Finite interpolation
for the full disk union, including probes at rims, is a hypothesis of
the upper bound. [Balance](../../TDCSG/Physics/CollectiveMemoryLoss.lean) ·
[Rate estimate](../../TDCSG/Physics/CollectiveMemoryRate.lean)

For equal-sized blocks of size $q$ on one orbit, the erased equality
classes of size $q$ identify the vanished blocks. Prescribed erased
labels obey the motion only on partially erased blocks. The unused
source labels must map bijectively to the unused target labels, and
then the untouched blocks account for a factorial number of assignments.
For instance on rows $001122$ and $110022$, erasing the first four slots
allows the vanished labels to exchange even under the identity motion.
The survivor phase is the square of the phase on label two. I independently
checked 23,040 symbolic diagonal comparisons for the three-pair partitions,
using every subset of the six slots and every injection of the three labels
into a four-label alphabet. The phase monomials agreed with the formula.
Every cross collision had identical surviving equality partitions, as
required for deletion of competing partitions. Padding slots can be
contracted against a fixed product vector in the relative operator, leaving
an arbitrary local operator on the affected data slots. The written rate
on an infinite orbit has lower bound
$(m-2e)_+(\log_2m-\log_2\log_2m)-O(m)$ in logical bits. The included
one-orbit converse sharpens the no-loss rate under simultaneous matching.
The written proof uses the free action of permutations of equally signed
labels on the projected basis, and a matrix unit in the group algebra.

In the spatial occupation example, the crop ranks are 45 and 47.
I independently found full rank modulo two for both occupation matrices,
which certifies full real rank. The joint loss has 34 offsets and both
chosen rows have the same four occupied lost offsets and distinct retained
patterns. A known joint loss therefore differs from correction against
every individual offset loss, where the full-rank diagonal tests force
dimension one. The exact-budget window schedule identifies the limiting
occupation rows used by the script. It leaves preparation and uncomputation
as separate requirements. [Memory replay](../../scripts/physics/CollectiveMemory.lean)

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/walls/GoldenRegistration.lean
caffeinate -i lake env lean --run scripts/physics/CollectiveMemory.lean
~~~

The library and all 23 example modules built in 11,758 jobs. The 20
unused-tactic warnings were in the existing eightfold and twelvefold
critical-radius modules. All 4,654 self-tests passed. The engine checked
16 animations without errors or labels closer than three pixels. Both
scripts passed. Fresh clients compiled through `TDCSG.Walls`,
`TDCSG.Physics` and `TDCSG`. I checked 698 local links and anchors,
parsed all eleven role files and compared the portable goal byte for byte.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all root kinds](referee-report-walls-star.md#reproducing-the-replay)
and the [axiom name capture](referee-report-duration-stride.md#verification-and-replay).
The module selector is

~~~lean
  let selected (m : Name) := m == `TDCSG.Walls.GoldenRegistration ||
    m.toString.startsWith "TDCSG.Physics.CollectiveMemory"
~~~

| Module | Theorems | Definitions |
| --- | ---: | ---: |
| `CollectiveMemorySingleton` | 5 | 8 |
| `CollectiveMemorySector` | 10 | 6 |
| `CollectiveMemoryLoss` | 4 | 2 |
| `CollectiveMemoryRate` | 4 | 2 |
| `GoldenRegistration` | 10 | 3 |
| Total | 33 | 21 |

All 54 public roots, including public generated equations and match
definitions, passed `#check` and `#print axioms`. Lean 4.36.0 accepted the
153,845,433-byte export from an empty environment. I matched every root by
name and kind. The closure contained 19,830 theorems, 6,830 definitions,
717 inductive types, 794 constructors, 719 recursors and two opaque
constants. Its axioms were `propext`, `Classical.choice` and `Quot.sound`.
The new Lean sources contain no proof placeholders, native decision
shortcuts or new axioms.
