# Independent review of the golden zoom and square capacity

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [golden zoom](walls-golden-correlation.md) differs from every tested
Penrose similarity already in unweighted pair frequencies. The [square
readout](physics-square-census.md) has exact capacity 52 at nine slots
and 402 at ten for the 61440 projective labels. Both statements require
care about what is counted. The zoom counts distinct sites. The square
counts strings in distinguishable slots, and the sharp bound uses only
strings containing at least three different letters.

## Golden zoom

**Lean scope.** In the three
[GoldenCorrelation modules](../../TDCSG/Walls/GoldenCorrelationCrop.lean),
the weight-zero condition puts the physical difference in $EO$. Reduction
by the fifth coordinate gives its four binary coordinates. Equality in
this quotient means an actual difference in $2EO$, by the weight-zero
hypothesis and the constant-vector kernel. The five roots become
$1,2,4,8,15$ in bit notation. Taking ordered exclusive-or differences
independently gave multiplicity five once, two ten times and zero five
times. The sixteen sign transforms give 25 once, 9 five times and 1 ten
times. The area coefficient has an arbitrary positive divisor. Positivity
uses compactness and strict overlap, with zero in the interior for
the eventual statement. Site occurrence uses density separately.
The enlarged displacement is absent even without an internal cutoff.
For the physical depth images the proved class inclusion runs outward.
The crop inequality checks both endpoints, closed bins and both one-sided
tie rules.

**Written limits.** The window in the local zoom comes from the
[depth-body sandwich](walls-depth-window.md#the-limiting-convex-body).
Use the zero seed, all signed endpoints in the closed disks, $r>R$ at
left continuity and an even class-preserving subsequence. Fix the
displacement before taking the crop limit. Scaling by $a$ comparable
to $L^{-1/2}$ makes both projected lengths of order $\sqrt L$.
The volume is unchanged. A fixed cell collar therefore costs
$O(L^{3/2})$ in volume, with another $O(L|h|)$ for keeping the second
endpoint in the disk. The lower estimate also works for singular
intersections by taking its positive part. The outer collar then
forces zero normalized contribution for a segment or point. Arbitrary
rim choices thus give the same limit. For a fixed original crop
$0<\delta<r-R$, apply this argument to the two dilated windows before
letting their relative slack decrease. This gives convergence for growing
crops of the actual depth images, without an effective depth threshold.

**Similarity and noise.** A bounded inflation translation sends closed
Penrose windows strictly inside their layers. Conjugating by any similarity
leaves $F=\varphi^4$ unchanged, including under reflection, and changes
the translation error to at most nine edge lengths. Area normalization
costs $F^2$, giving $\gamma(Fh)\ge F^{-2}\gamma(h)$. The same inequality
fails at a large $(\zeta^2-1)\varphi^{6j}$ in the zoom. This comparison
allows arbitrary physical translations and all internal shifts with
the stipulated window rules. It imposes no condition on a selected
subset of a disk orbit.

A bin wide enough to include zero may contain only self-pairs, even
for an arbitrarily large edge scale. Such pairs can stay in place
in the enlarged bin. A single pair of distinct sites supplies the
scale bound for all pairs. With position error $m$, the inner displacement
error adds $2m$ before inflation and the outer measurement adds $2m$
after it. Scanning about a measured displacement adds a further $2Fm$
to the enlarged bin, giving the stated $(8F+4)m$ margin after returning
to true coordinates. Counts require distinct detections. Presence alone
survives collisions when the outer bin excludes zero.

**Fourier check.** With the negative exponential in both variables,
Poisson summation uses the dual point $(-k,-k')$ to recover the test
value at $k$. The second transform contributes the squared modulus of
the window transform. The ordered shifts give the squared class sum.
The factors $1/V$ from the pair density and Poisson summation give the
correct central peak, the squared site density. For compactly supported
real smooth windows the periodization is absolutely convergent.
A positive cutoff on each compact reciprocal crop controls the squared
amplitudes of a difference by its squared internal $L^2$ norm. This
justifies passage to an indicator even at dense peak locations. Pointwise
convergence of amplitudes alone would leave open a diffuse term. For
separate Penrose windows use the estimate per layer before summing
amplitudes. The layer phases change sign with the Fourier convention
and the common internal shift cancels in intensity. The limit ratios
at small internal coordinate follow from $1,\varphi^2,\varphi^2,1$
for the four areas in units of the small pentagon. The measure argument
and all limits here are written proofs.

**Independent numerical control.** I ran the Python block in the
[guide](walls-golden-correlation.md#reproducible-controls-for-a-paired-plate)
and obtained all displayed counts. I then enumerated
$x=a+b\varphi+\zeta(c+d\varphi)$ with integer coefficients, using
$\zeta^2,1-\varphi$ internally. For $|x|\le64$ and $|x^\star|\le2$ the
two real coefficients in the physical basis have magnitude below 68
and their conjugates below 3.5 by the sines of the basis angles. Thus
$|b|,|d|\le33$ and $|a|,|c|\le30$ suffice by subtraction.
I tested polygon edges with oriented areas and perturbed the singular
shifts by $\pm10^{-7}$. The same triples resulted for every radius,
including $(833,92,0)$ at 64 for the full zoom. I inverted the real
four-column lattice matrix and integrated the exponential over the ten
triangles by its power series through degree 53. The four intensities
were approximately $0.004318643785$, $0.001061323533$,
$0.000004684855$, $0.000063187891$. These floating-point checks concern
model windows. The next comparison should use distinct actual depth
endpoints at the same crop and scale.

## Square action and signed projection

The [readout test](../../TDCSG/Physics/ActionReadoutQuotient.lean)
requires scalar matrix entries for every pair of chronological words,
with zero common scalar across distinct requested labels. It includes
the identity and all off-diagonal logical entries. The output compares
input-indexed counters at equal planar permutation. All slots see
the same word. I generated the group independently by appending each
forward generator to a permutation and six counters, using the current
image for each counter update. Each of the four fixed orientation
pairs gave the identical 122880 lifts, with 120 permutations and
1024 diagonal elements. The [smooth action](../../TDCSG/Smoothing/SquareLift.lean)
uses the tuned order-three or order-four profile and one spin line.
The table equality holds without a word length bound. Seven repeated
turns can simulate an inverse. The capacity counts slots, so this
change of spelling is allowed.

**Converse.** The common-character restriction preserves dimension
for a nonempty logical alphabet. Its stabilizer $K$ fixes the restriction
on the erased subgroup. A full extension can have a smaller stabilizer.
If two strings use at most two sites each, a common omitted site
forces their common residue shift to vanish. The reference $z$ of
reduced occupancies is consequently supported in every such string
in the sector. Its pointwise stabilizer $H$ lies in $K$ by invariance
of the erased subgroup. The case of empty $z$ gives $H$ equal to the
whole planar group.

I checked the denominator in the signed sum at the **inverse image**
of $z$. Comparing two lifts of the same permutation changes that gain
and the output coordinate by the same diagonal character. Appending
a lift fixing $z$ acts within each block $Hp$. A conjugated left
quarter turn fixes any specified two sites with zero ticks there,
but has negative permutation sign. It kills every short coordinate
in the signed sums, including the empty string. The sums remain
independent because their blocks are disjoint and all weights nonzero.
For the other coordinates one value determines a whole free $H$-orbit.
Expanding each assigned orbit by $pp_0^{-1}$ for a fixed representative
$p_0$ gives the required $|K|b$ distinct free strings. This proves the
sharp upper bound on arbitrary complex columns. The independent
[Hall construction](physics-action-readout.md#3-an-upper-and-lower-bound-for-each-restriction)
attains the bound. At $k=0$ every permitted label has zero capacity.
An empty logical alphabet is feasible at any length.

**Count.** I used a separate recursion appending one named letter at a
time. The state consists of five counts relative to letter zero modulo
four and a six-bit mask of sites seen. Letter zero decrements all five
residues. Letter $j>0$ increments just entry $j$. Set the corresponding
mask bit and accumulate multiplicities. At length $k>0$ the total was
$6^k$, and removing the masks of size below three discarded
$6+15(2^k-2)$ strings. I grouped the 1024 characters by their values
on subgroup generators and evaluated each restriction stabilizer using
the 120 permutations. No sorting was used. Missing extensions counted
as zero. The projective answers agree with the Lean table through
17 slots. At eight, ten named extensions are missing and a separate
1056-string extension has no free string. The remaining compatible
extensions start at 1120 free strings. At nine, six extensions have
6976 strings with 6300 free. At ten there are fifteen minima with
48512 strings and 48240 free. The two floors at ten are 404 and 402.

The [census](../../TDCSG/Physics/SquareCensus.lean) supplies the premise
to the conditional theorem in ActionReadout, proving both existence
and maximality of 52 at nine. The [all-length formula](../../TDCSG/Physics/SquareCensusCapacity.lean)
uses finite maxima and minima. Only the projective case has the stated
sorted-quintuple criterion. The Lean result concerns the exact Gram
test. Extension of a decoder to an arbitrary channel on the whole
space and the claims about adaptive discrimination are written arguments.
Erasing a physical slot requires additional cross terms between lost
letters.

## Four allowed label resolutions

The following classification and specialization are written deductions
from the abstract theorem. In units of a quarter turn the diagonal group
is $D=\{d\in(\mathbb Z/4)^6:\sum d_i=0\}$. The structure Erasure
requires an invariant subgroup $B$ of $D$ containing the scalars $Z$.
Every element has a spelling by the diagonal characterization. The
scope excludes normal subgroups with nontrivial planar projection.

The possibilities form the chain
$$
 Z \ <\ 2D \ <\ B_{64} \ <\ D,
 \qquad B_{64}=\{d\in D:d_i\equiv d_j\pmod2\text{ for all }i,j\}.
$$
Here $2D$ consists of all product-one signs. For each nonscalar sign, either the sign
or its scalar translate is a two-site sign. By pair transitivity its
conjugates generate $2D$. A vector of mixed parity doubles to a
nonscalar sign. Its mod-two images under permutations span every
even-weight pattern. Indeed a nonconstant even pattern has weight
two or four. Pair transitivity gives all patterns of that weight,
and two four-subsets meeting in three sites sum to a pair. Hence mixed parity gives $D$.
If there is an all-odd vector, the entries equal to three form a set of
odd size. Its orbit under triple transitivity has more than two members,
so subtracting a translate gives a nonscalar sign. With no mixed parity
this generates precisely $B_{64}$ together with the odd vector.
Independent closure of each orbit with $Z$ gave the same chain.

| Erased subgroup order | Labels | Six slots | Seven | Eight | Nine | Ten |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 61440 | 0 | 0 | 0 | 52 | 402 |
| 32 | 3840 | 0 | 11 | 140 | 720 | 6030 |
| 64 | 1920 | 0 | 23 | 140 | 1440 | 8280 |
| 1024 | 120 | 90 | 630 | 3360 | 20160 | 117120 |

The table is an independent evaluation of the formula. The projective
row is also proved in Lean. For $B_{64}$ take the generators of $2D$
and $(3,1,1,1,1,1)$. At fixed length the former detect the odd-site
set $U$ up to complement. The latter reads $k+2n_0$ modulo four and
resolves that complement. Thus the restriction is exactly $U$, with
stabilizer order $120/\binom6{|U|}$. Each extension has residues
$1_U+2\,1_V$ of total congruent to $k$ modulo four. Among the four
common shifts, adding one or three changes the total by two modulo
four. Adding two complements $V$. This leaves the least total
$|U|+2\min(|V|,6-|V|)$.

At six slots and $|U|=0$, take a singleton $V$. The totals are two
and ten. Adding four to one count uses at most two letters. At
$|U|=2$, take $V=U$. The totals are six and ten. The shape $(3,3)$
has 20 strings and zero free strings. The stabilizer has order eight.
Every other admissible shape in this restriction has at least
20 strings. For $|V|=2$ the other shapes are $(3,2,1)$ and
$(2,2,1,1)$. At $|V|=0$ one adds four to $(1,1)$ in any of six places.
Thus the unrestricted minimum would give two logical dimensions. For $|U|=4,6$
take $|V|=3,2$ respectively, giving least total ten. Thus even exact
identification fails at six. At seven take $|U|=3$. The smaller
$|V|$ is zero or two, and the least free count is 140 at $(3,3,1)$.
All three odd sites occur, and the stabilizer has order six. Five
odd sites permit a missing extension, while a singleton $U=V$ gives
total three with one block of four to add and no free strings.
This proves the seven-slot optimum 23. The [sign-quotient counts](physics-action-readout.md#7-intermediate-readout-up-to-product-one-signs)
for a triple at nine give 8640 free strings at the minimum, now
divided by six. One odd site has the 6300 obstruction and five have
the $(3,3,1,1,1)$ obstruction of 10080, both with stabilizer 20.
Hence the nine-slot optimum is 1440.

## Oscillating minima

The nonperiodicity argument in the census guide is a written consequence
of the finite Fourier calculation. For lengths divisible by four,
the two scalar terms give $6^k/512$. After them the largest modulus
is $\sqrt{20}$. The constraint on the sum of the six exponents rules
out $\pm4\pm2i$ and $\pm6i$. Each of $\pm2\pm4i$ has 15 terms.
The coefficient at $2+4i$ has real part 15 only if every four-subset
sum vanishes modulo four, hence all residues agree. The finite gap
persists on small arcs, dominating the $4^k$ remainder and the
$O(2^k)$ short-string correction. The trace of the ratio to the conjugate
is $-6/5$, excluding a root of unity. Every progression of multiples
of $4p$ visits both arcs, ruling out even an eventual period for
membership of the trivial profile in the minimizing set.

The common lesson is that finite Fourier data can locate an obstruction
while the physical count still needs its own proof. A useful next test
for the square is to retain the 1920 labels and erase one flagged
physical slot. The signed projection supplies a benchmark before
conditioning on the lost letter.

## Reproducing the checks

From the project root with installed dependencies, use
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`.
The aggregate build passed. It replayed unused-tactic warnings in
CriticalRadius/Eight and CriticalRadius/Twelve. Both example files
passed under `lake env lean`, and both experiments passed under
`lake env lean --run`.

* [Golden correlation examples](../../scripts/walls/GoldenCorrelation.lean)
* [Square census examples](../../scripts/physics/SquareCensus.lean)
* [Action counts](../../scripts/physics/ActionReadout.lean)
* [Collective ranks](../../scripts/smoothing/CollectiveRanks.lean)

Fresh examples importing only `TDCSG` checked the initial multiplicities
two and zero, an arbitrary bin on side one, absence of the enlarged
displacement in an actual depth image, the order-four table at arbitrary
orientations, zero capacity for every allowed subgroup through two slots,
five versus six qubits at nine, 402 at ten and the $(3,3)$ obstruction.
The project test driver passed all 4654 self-tests, the 16 PILean
animations and the label spacing check.

For the [root export](referee-report-physics-kernel.md#reproducing-the-replay)
with the [kind extension](referee-report-walls-star.md#reproducing-the-replay),
select modules starting with `TDCSG.Walls.GoldenCorrelation` or
`TDCSG.Physics.SquareCensus`. I matched the 14 module names to the
source files and checked all 170 visible roots, including generated
declarations. The roots comprise 125 theorems, 42 definitions and one
each of inductive type, constructor and recursor. Both the printed
dependencies and exported axiom records gave exactly `propext`,
`Classical.choice` and `Quot.sound`.

Lean's default kernel accepted the 279112480-byte export from an empty
environment using `leanchecker --from-export`. The roots matched by kind
among 31695 theorems, 9926 definitions, 1017 inductives, 1124 constructors
and 1019 recursors. This replays the selected declarations and their
dependencies. The numerical experiments and the written arguments
require the separate checks described above.
