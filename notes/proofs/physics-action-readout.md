# Reading the motion while preserving a quantum message

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A single unknown word moves all the registers. On the
[adjacent squares](smoothing-square-lift.md) one can ask for the planar
permutation, some of its phases, or its entire action up to common phase.
The decoder must return the requested label and an arbitrary quantum
message. How much space is left for the message?

| Requested label | Labels | First exact length | Logical dimension there | At nine |
|---|---:|---:|---:|---:|
| Planar permutation | 120 | 3 | 1 | 20160 |
| Action up to product-one signs | 3840 | 7 | 11 | 720 |
| Action up to common phase | 61440 | 9 | 52 | 52 |

Lengths count distinguishable parallel slots, without a side system.
At eight slots the sign quotient supports 140 dimensions. For the full
projective action, eight slots can achieve success $60239/61440$ at every
label when only identification is required. Even adaptive forward queries
with an ancilla cannot do better on average.

**Proof status.** The [public Lean module](../../TDCSG/Physics/ActionReadout.lean)
proves the group and quotient counts for the planar and projective labels,
the two general sector bounds, the planar threshold, a six-dimensional
planar code at four, the parallel impossibility at eight for projective
readout and the **unconditional upper bound of 52** at nine.
The [square census](physics-square-census.md) proves that every odd
frequency has at least 6300 free strings. Its theorem
[projective_nine](../../TDCSG/Physics/SquareCensus.lean) supplies this
premise to `projective_optimum`, proving **attainment of 52**. Section 5
also gives a direct count. The census gives an exact formula for every
allowed erased subgroup at every length. The numerical planar and
sign-quotient specializations beyond the cited Lean results use the
written counts below. The adaptive claims and optimal success at eight
are written arguments with a finite rank calculation. The [readout experiment](../../scripts/physics/ActionReadout.lean)
and [collective ranks](../../scripts/smoothing/CollectiveRanks.lean) give independent
finite counts. Running an experiment supplies no Lean proof of its output.
The [referee report](referee-report-sparse-readout.md) records the checks
through `TDCSG.Physics` and `TDCSG` and the empty-kernel replay.
The [census review](referee-report-census-correlation.md) checks the
sharp formula and gives a written classification of all four allowed
resolutions, including the quotient with 1920 labels.

## 1. Which actions?

Use the chronological words and zero-based site order of
[SquareLift](../../TDCSG/Smoothing/SquareLift.lean). At either tuned
order, three or four, `action_eq_table` identifies the actual forward
action for every fixed pair of orientations with the signed word table.
Seven uses of the fixed orientation can implement a letter of the other
orientation because eight uses return both the site and its spin phase.
For one letter $A$ or $B$ the positive planar
permutations are $(0\,1\,2\,3)$ and $(1\,0\,4\,5)$. Every moving
site gains one eighth of a turn in the spin phase. An inverse subtracts
one eighth. Write $U_w|i\rangle=\phi_w(i)|\pi_w i\rangle$. The
$k$-slot action sends a basis string $y$ to $\pi_w\circ y$ with
amplitude $g_w(y)=\prod_a\phi_w(y_a)$.

The [planar action](../../TDCSG/Physics/ActionReadoutSquare.lean) is
sharply triply transitive. Every ordered triple of distinct sites is
reachable by `three_transitive`. To see uniqueness, fix the first two
sites of a triple and take the opposite of the third in the cycle of
the other four. The finite table `opposite` commutes with both generators
and their inverses, checked on all triples. The triples $(0,2,1)$,
$(1,2,0)$ and $(0,1,2)$ give $3,4,5$. Thus three images determine six.
Conjugation gives the result for any starting triple. There are
$6\cdot5\cdot4=120$ permutations. Equivalently the identification
$1,2,4,3,0,\infty$ in chart order gives fractional linear actions
on the projective line over the field of five elements.

The [diagonal kernel](../../TDCSG/Physics/ActionReadoutDiagonal.lean)
$D$ consists of fourth roots of unity with product one. Bipartiteness
forces an even number of moves on each returning path. The sum of the
six counters changes by four modulo eight at each letter, while the
permutation sign flips. A planar return therefore has sum zero. The
pair loops add opposite fourth roots to any two sites, so the first
five even counters can be set arbitrarily with the last forced.
Thus $|D|=4^5=1024$, the lifted group has order 122880 and the scalar
subgroup $Z$ consists of $\pm I$. In particular there are 61440
[projective actions](../../TDCSG/Physics/ActionReadoutLabels.lean).
The theorem `same_projective` checks equality up to one complex unit
scalar. Different spellings of the same action carry no extra label.

## 2. What the decoder returns

Choose a planar-invariant subgroup $Z\subseteq B\subseteq D$. Erase
the information distinguishing actions inside a coset of $B$. This is
a choice of resolution for the answer. No physical slot is lost.
Let $J$ be an isometry with columns $J_i$. Abbreviate the collective
unitary by $V_u=U_u^{\otimes k}$. The test `Readout` is
$$
 J^*V_u^*V_v J = c(u,v)I,\qquad c(u,u)=1,\qquad
 c(u,v)=0\quad\text{if }uB\ne vB .
$$
Here and below word cosets refer to their lifted actions. These conditions
mean that the decoder can keep the coset and the quantum message.
Indeed a decoding isometry must send $V_u J_i$ to
$|uB\rangle|i\rangle|e_u\rangle$. Purity of the recovered message on
each basis vector and on all pairwise superpositions forces the environment
to be independent of $i$. Inner products give the test. Conversely use
the Gram vectors of $c$ within each coset as the environments. Taking the
indicated outputs preserves all inner products and defines an isometry
on the occupied span. An extra flag for the orthogonal complement completes
it to a channel. This channel argument is on paper.

The [character reduction](../../TDCSG/Physics/ActionReadoutQuotient.lean)
is exact. Choose a nonzero coordinate $x$ of the first column and let
$\theta$ be its character on $B$. Apply
$\sum_{d\in B}\overline{\theta(d)}V_d$ to every column. It kills all
other restrictions, since translating the sum by a group element multiplies
it by the character ratio. At $x$ the multiplier is $|B|$. Expanding both
sides of the Gram test shows that the projected columns still have a common
positive squared norm and vanish in every rejected cross term. Prepending
an erased action leaves the coset unchanged. Normalize to obtain a code
of equal dimension with just one restriction. This proves existence of
a new code. It makes no claim that projecting an unknown input succeeds
with certainty.

On this new code the omitted spelling contributes only a scalar. Choose
one representative for each label. The output columns indexed by label
and message must be orthonormal and this suffices by `Pure.readout_iff`.
[Joint.decode](../../TDCSG/Physics/ActionReadoutBasic.lean) computes
the decoder on arbitrary coherent sums of those columns by taking their
inner products with the received state. For a matrix unit between
$(g,i)$ and $(h,j)$ the two partial traces give
$$
 \delta_{gh}|i\rangle\langle j|,\qquad
 \delta_{ij}|g\rangle\langle h|.
$$
These are `Joint.logical` and `Joint.complement`. Hence every logical
observable is readable without touching the label. Conversely the label
alone carries no information about a normalized input at a fixed action.
On the representative span the two matrix algebras are mutual commutants,
by the matrix units of a full product as in
[rectangular records](physics-rectangle.md). Measuring the label leaves
the message intact but destroys coherence across different outcomes.
Phases of coherent superpositions of *spellings* still depend on their
representatives. An uncontrolled query supplies no phase reference.
This distinguishes this readout from a [controlled selector](physics-loop-selector.md)
or a decoder with [overlapping erased records](physics-record-holonomy.md).

## 3. An upper and lower bound for each restriction

Write $\chi_y(d)=\prod_a d_{y_a}$ for a diagonal action. Fix $x$
and its restriction $\theta=\chi_x|_B$. The extensions are
$\chi=\chi_x\psi$, with $\psi$ a character of $D/B$ pulled back to
$D$. Let $q(\chi)$ count their strings and $q_*(\chi)$ their strings
using at least three letters. Those are exactly the strings with trivial
planar stabilizer, by sharp triple transitivity. Let $m$ be the size of
the planar stabilizer of $\theta$, so its orbit has length $L=120/m$.
For a fixed restriction the largest dimension satisfies
$$
 \min_\chi \left\lfloor q_*(\chi)/m\right\rfloor
 \ \le b_{\max}(\theta)\le\
 \min_\chi \left\lfloor q(\chi)/m\right\rfloor .
$$
Missing sectors enter as zeros. Maximize over the restrictions to
obtain the overall optimum. The [two Lean bounds](../../TDCSG/Physics/ActionReadoutBounds.lean)
use exactly this $m$. The [signed projection](physics-square-census.md#a-signed-converse-for-every-erased-subgroup)
sharpens the upper bound to the lower one for every such restriction.
The contribution of a string with fewer than three letters vanishes
in the signed sums, even for arbitrary encoding columns.

**Upper bound.** Take the $m$ distinct planar lifts fixing the restriction
and all $b$ columns. Apply the unnormalized $\chi$-projector over $D$ to
these $mb$ vectors. Pair each projected vector with every original
translate. Different planar parts give zero even with a diagonal inserted.
At equal planar part only $B$ remains and its phase cancels the projector
weight, giving $|B|\delta_{ij}$. Thus the projected vectors are independent
and lie in a space of dimension $q(\chi)$. See
[component_independent](../../TDCSG/Physics/ActionReadoutSector.lean).
For $B=Z$ the factor is 120 in **every** compatible sector. For $B=D$
there is only one extension, and the factor can be one.

**Lower bound.** Assume $q_*(\chi)\ge mb$ for each extension. Each planar
orbit of free strings meets their union in at most $m$ places. Indeed any
transport between strings of restriction $\theta$ preserves $\theta$.
Create one request per pair $(\chi,i)$ for an orbit meeting its sector.
A collection touching $a$ distinct sectors contains at most $ab$ requests
and has at least $amb/m=ab$ available orbits, since sectors are disjoint.
[Hall selection](../../TDCSG/Physics/ActionReadoutPacking.lean) gives
distinct orbits and one string $y_{\chi,i}$ per request.

Encode $i$ as the normalized equal sum over $\chi$ of those strings.
Distinct planar images or distinct messages have disjoint supports.
For one permutation, use a diagonal before a fixed lift. The inner product
for two residual phases is their character ratio averaged over all
extensions. The fixed lift phases cancel. The remaining Fourier sum is
zero for distinct cosets and one for equal cosets. Lean proves the
orthogonality with the actual `act` operators, then applies `Pure.readout_iff`.
This is the extra orbit constraint beyond the smallest-sector rule for
[diagonal controls](physics-phase-code.md).

## 4. Reading just the planar permutation

Without ancillary space $6^2<120$. At three slots a single ordered
triple of distinct sites suffices. In the sectors with occupancies
$(3)$, $(2,1)$ and $(1,1,1)$ the pairs $(q,m)$ are respectively
$(1,20),(3,4),(6,6)$, so no message of dimension two remains.
At four slots take the six choices of positions for the repeated $0$
in a string with two zeros, one $1$ and one $2$, putting the singletons
in increasing order. The equality pattern identifies the logical column,
the three images identify the action, and every column has phase
$\phi(0)^2\phi(1)\phi(2)$. These six dimensions work for every word,
as proved by `planar_six`.

The planar maxima for lengths four through nine are $6,30,90,630,3360,20160$.
For the first four use the ordered profiles
$(2,1,1,0,0,0)$, $(2,1,1,1,0,0)$, $(2,1,1,1,1,0)$,
$(2,2,1,1,1,0)$ in the projective-line order $0,1,2,3,4,\infty$.
The stabilizers have orders $2,2,4,2$ and all strings are free.
At eight and nine take a class with trivial planar stabilizer.
[CollectiveRanks](../../scripts/smoothing/CollectiveRanks.lean) checks these
witnesses and the maximum of the upper bound by finite enumeration.
These planar bounds concern simultaneous readout. The transmission-only
problem uses a different test inside the stabilizer.

## 5. Why nine queries suffice, and why 52 is sharp

For $B=Z$ the characters of $D$ are six residues modulo four, up to
adding a common residue. Pair loops separate any two assignments which
differ by more than such a shift. This lists $4^5$ characters, all of
them. Compatibility with $-I$ requires the sum to have parity $k$,
leaving 512 classes. For a string use its occupancy residues. Of the
four shifts, two have sum $k$ modulo four. They differ by two.

**Necessity even with adaptive controls.** Restrict the oracle to the
512 projectively distinct diagonal actions. After eight forward queries
the amplitudes of a purified algorithm are linear combinations of length-eight
characters. A query multiplies by a coordinate, and every fixed operation
takes linear combinations. Intermediate measurement records can be kept
coherently. An algorithm stopping early on a classical branch can feed
extra calls into fresh slots and retain those outputs as unused parts of
the purification. The upper bounds apply to deterministic protocols with
uncontrolled forward calls. Inverse or controlled oracles, postselection
and coherent superpositions of different query counts are outside this model.

For $(1,1,1,3,3,3)$ both admissible shifts require at least twelve letters.
Thus the output vectors span fewer than 512 dimensions. Perfect discrimination
would require 512 mutually orthogonal outputs. This rules out every length
through eight. The adaptive argument is on paper. The [parallel Lean
obstruction](../../TDCSG/Physics/ActionReadoutEight.lean) tests the equivalent
character $(0,0,0,2,2,2)$ against five individual pair returns and applies
the sector bound with an empty sector.

**All odd frequencies at nine.** Choose the smaller total of the two
admissible shifts. The sums of corresponding coordinates are two or four,
so this total is at most twelve and must be one, five or nine. The following
table counts free strings without enumerating $6^9$ possibilities. Drop
zero parts when displaying a shape, retaining six named sites. A shape
with counts $n_i$ contributes $9!/\prod_i n_i!$ in each specified order
of the counts. A fourth-power addition means adding four to one site.

| Least total | Positive parts | Free contributions used |
|---:|---|---:|
| 1 | $1$ | $\binom52\cdot630=6300$ |
| 5 | $3,2$ | opposite shift $2,2,2,2,1$ gives 22680 |
| 5 | $3,1,1$ | $3\cdot2520+2\cdot504+72=8640$ |
| 5 | $2,2,1$ | $3\cdot3780=11340$ |
| 5 | $2,1,1,1$ | $2\cdot7560=15120$ |
| 5 | $1,1,1,1,1$ | $15120$ |
| 9 | $3,3,3$ | opposite shift $2,2,2,1,1,1$ gives 45360 |
| 9 | $3,3,2,1$ | opposite shift $3,2,2,1,1$ gives 15120 |
| 9 | $3,3,1,1,1$ | $10080$ |
| 9 | $3,2,2,1,1$ | $15120$ |
| 9 | $3,2,1,1,1,1$ | $30240$ |
| 9 | $2,2,2,1,1,1$ | $45360$ |

At total five, except for $(3,2)$, add four to empty sites. For
$(3,1,1)$ also count the three occupied-site additions. At total
nine the patterns $(3,2,2,2)$ and $(2,2,2,2,1)$ shift to total five. The other
partitions into at most six parts of size at most three are displayed.
At total one the free strings must add two blocks of four at distinct
unused letters. All counts in the table are lower bounds and equality
holds at the first row. Therefore every odd sector has at least 6300
free strings. Since $120\cdot52=6240$, the construction in §3 gives
52 dimensions and, in particular, a pure identification probe. The
decoder is fixed and acts on the same nine slots. Five complete qubits
fit inside the logical space.

**The converse needs more than string counting.** In the sector of
$0^9$, the possible shapes are $0^9$, $0t^8$, $0^5t^4$ and $0t^4u^4$
in all orders, with $1,45,630,6300$ strings. The elementary bound gives
$\lfloor6976/120\rfloor=58$. To improve it, use the sign of a permutation.

Let $P$ project to this sector, $w_p$ be the chosen lift of permutation
$p$, and $s=p^{-1}(0)$. For every message column take the six sums
$$
 Y_{s,i}=\sum_{p:p(s)=0}
 \frac{\operatorname{sgn}(p)}{g_{w_p}(s^9)}P V_{w_p}J_i .
$$
The $120b$ projected translates were proved independent. Each of the
$6b$ sums has nonzero coefficients on a separate nonempty block, so
the sums are independent. For any word $w$ fixing zero on the plane
and any string $y$ of this sector, their coordinate rows obey
$$
 Y_{s,i}(\pi_w y)=
 \operatorname{sgn}(\pi_w)\frac{g_w(y)}{g_w(0^9)}\,Y_{s,i}(y).
$$
Indeed postcomposing a lift by $w$ permutes the summands in the same
block. Two choices of lift of the new permutation differ by an output
diagonal. It acts identically at $\pi_w y$ and $0^9$, so the normalization
removes the discrepancy. This is the
[signed transport identity](../../TDCSG/Physics/ActionReadoutSign.lean).

For a string using only $0,t$, carry them to the two inactive sites of
the left twist, turn once and retrace. The conjugate is odd, fixes
the string and has amplitude one on both sites. The identity forces
every signed sum to vanish there. This also removes $0^9$.
The remaining strings have one zero and two other letters four times
each. To see the shape directly, comparing the pair returns gives
$n_t+1\equiv n_0\pmod4$ for each $t\ne0$. With total nine this forces
$n_0\equiv1$ and every other count divisible by four. Choose the zero
position, pick a fixed anchor among the other eight positions, and
choose its three companions. Sharp triple transitivity supplies any
ordered pair of nonzero names while fixing zero. Thus
$9\binom73=315$ coordinates determine all the sums. Their independence
forces $6b\le315$, or $b\le52$. Both the
[signed rank bound](../../TDCSG/Physics/ActionReadoutNine.lean) and
[315-coordinate cover](../../TDCSG/Physics/ActionReadoutCover.lean)
are in Lean. The proof does not assume the initial code is a string
code or that the group extension splits.

## 6. How close eight queries come

Here the input is uniform over the 61440 projective actions and the
only task is to identify the action. Since $(-I)^{\otimes8}=I$, the
eighth tensor power is a genuine representation of the projective
group. Every purified adaptive output amplitude is a linear combination
of matrix entries of this representation. Expand the eight successive
calls over all intermediate input and output indices. The intervening
operations supply coefficients independent of the oracle. Thus the
dimension of the span of final states is at most the dimension of the
space of matrix-entry functions.

**Ten missing frequencies.** Each input string gives functions with
one prescribed character under right multiplication by $D$. Such a
function is determined by 120 values, one per planar representative.
Among the even characters choose the smaller admissible total as in §5.
A missing class requires both totals twelve. This forces six odd entries,
three of them threes. The opposite shift identifies complementary choices,
leaving $\binom63/2=10$ missing. There are 502 occupied classes.

**One further lost dimension.** The trivial sector consists of an
eightfold repetition or two blocks of four on distinct letters.
Taking the fourth power of a moving phase gives $-1$, the ratio of
the two endpoint colors on the bipartite graph. On each two-block
string rescale the basis vector by the product of its two site colors.
This fixed basis change removes the phases. There is one permutation
action on letters and 35 copies on ordered distinct pairs, because the
block containing slot one chooses three further positions. Letter
indicators are sums of pair indicators. For a prescribed ordered pair
image the fiber is a coset of a group of order four containing an odd
permutation, by conjugating a quarter turn. The sum of permutation
signs on this fiber is zero. All these functions are orthogonal to sign,
so the trivial sector contributes at most 119 dimensions. The total
bound is
$$
 501\cdot120+119=60239 .
$$
For each outcome of a positive measurement, the correct probability
is bounded by the trace of the effect on the state span. The outcome
effects sum to the identity. Summing the trace bounds and dividing
by 61440 proves the claimed upper bound.

**Attaining the span.** A nontrivial occupied class of least total
eight has at least three letters and at least $8!/(3!3!2!)=560$ strings.
At a minimum total of four there are at least two letters, and adding four at
one unused site gives at least $8!/(4!3!)=280$ free strings. Hall selection
therefore supplies one representative from each of the 501 classes,
with no planar orbit used twice. The orbit span of their sum contains
all those strings by diagonal projection and all 120 images of each.

In the trivial sector place each of the 30 ordered pairs in its own
one of the 35 copies. The translates of their sum are vectorized pair
permutation matrices. For two permutations agreeing on $f$ letters the
Gram entry is $f(f-1)$. The finite row reduction in
[CollectiveRanks](../../scripts/smoothing/CollectiveRanks.lean) gives rank 119
modulo 101. A nonzero minor modulo 101 is nonzero over the complex
numbers, and the sign argument supplies the other inequality. Add this
vector to the previous sum. All components can still be extracted by
diagonal projection, so a single vector has the full 60239-dimensional
orbit span.

**Preparing a fixed probe.** Write its translates as $v_g$ and let
$S=\sum_g v_gv_g^*$. This operator commutes with all actions. On its
range put $w_g=S^{-1/2}v_g$. These vectors form a single orbit and
$\sum_g w_gw_g^*=I$ there. They have equal squared norm
$60239/61440$ by taking traces. Send $w_1/\|w_1\|$ and use the effects
$w_gw_g^*$, completing on the unused orthogonal complement in any way.
The correct probability at each action equals $\|w_g\|^2$. This attains
both the average and the worst-case bound. The inverse square root is
used in designing the known probe and measurement. No filtering of
the unknown output is required.

## 7. Intermediate readout up to product-one signs

Take $B=D^2$, the 32 diagonal signs of product one. Each restriction
is the set of sites of odd multiplicity, up to complement. Its parity
is fixed by the length. Singletons, pairs and complementary triples
have orbit sizes $6,15,10$ by triple transitivity. Their stabilizer
sizes are $20,8,12$. The empty subset has stabilizer 120.

Write a representative as $u+2v$ with binary vectors $u,v$. For a
specified restriction, $u$ is one of the two complementary parity
subsets. After fixing the total modulo four the two admissible shifts
replace $v$ by its complement. The least total is
$|u|+2\min(|v|,6-|v|)$. There are 32 extensions per restriction.

* **Through six.** At six choose the larger parity subset, of size four
  or six, and $|v|=3$ or $2$ respectively. In both cases the least
  total is ten, so the missing extension rules out a nonzero code.
  Padding a shorter code by fixed unused slots preserves readout.
* **Seven.** Singleton parity fails by choosing five odd sites and
  $|v|=3$, giving eleven. Triple parity has $|v|=0$ or $2$ after
  minimization. All its strings are free. At zero add four to any
  site, giving $3\cdot42+3\cdot210$ strings. At two the most concentrated
  shape $(3,3,1)$ gives $140$ with no alias. Thus the answer is
  $\lfloor140/12\rfloor=11$.
* **Eight.** The missing class of §6 rules out empty parity. With two
  odd sites the smaller $|v|$ is one or three. At one, adding four to
  unused sites of $(3,1)$ or $(2,1,1)$ gives at least $4\cdot280$ or
  $3\cdot840$ free strings. At three both shifts occur and even the
  most concentrated shape $(3,3,2)$ gives $560$ per shift. With four
  odd sites the smaller $|v|$ is zero or two. At zero, adding four to
  occupied sites gives $4\cdot336$. At two, $(3,3,1,1)$ gives exactly
  1120 strings, with no other shift and no short strings. Both bounds
  give $1120/8=140$.
* **Nine.** In §5 the triple-parity rows have at least 8640 free strings.
  At $(3,1,1)$ the other admissible total is thirteen, so exactly 8640
  strings occur and all are free. Each triple restriction has such a
  row. The two bounds agree at $8640/12=720$. Singleton parity has the
  sector of size 6976 with stabilizer 20 and cannot improve this value.

Thus at nine slots, keeping the full phase label in place of the sign
quotient reduces the exact logical dimension from 720 to 52. Merely
dividing the dimension by the 32 residual possibilities would miss
the changing stabilizer and the disappearing short strings.

## Checks and next question

    lake build TDCSG.Physics.SquareCensus
    lake env lean --run scripts/physics/ActionReadout.lean
    lake env lean --run scripts/smoothing/CollectiveRanks.lean

The first script imports the result and lists the axiom dependencies.
It recurses over residue-compatible placements of each letter in the
remaining slots. It checks total mass, extension multiplicities, missing
sectors, both sign-quotient bounds through nine and the six bottleneck
sectors. The second script enumerates weak compositions independently
and checks the pair-action Gram rank. The proof of the 6300 lower count
above uses neither experiment. Use
`lake env lean scripts/physics/SquareCensus.lean` to check the unconditional
capacity results.

A next test is to erase one physical register while requiring a quotient
label. At a fixed lost position the erased letter can carry which-string
information. The disjoint-orbit argument alone no longer controls
off-diagonal logical matrix units. One must compare the conditional Gram
matrices for each erased letter and the cross terms between erased letters,
as in the [matching-code tests](walls-matching-code.md).
