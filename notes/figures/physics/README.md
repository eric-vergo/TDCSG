# Disk orbits in paired plates

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../../LICENSE)

Which features of a fivefold pattern follow from the disk moves? Start
with the same 1,561 points in plates 1–3. They admit both a locally
matched fan and a fan with an unavoidable mismatch. The boundary, spin
and memory plates then track what extra information the words carry.

The dark fields show computed points, paths or records. The white panels
explain the tests. **Rendering is approximate.** The generator checks
discrete examples with integers. Plates 16 and 17 use floating-point turns
and pseudorandom letters. The computations are separate from the
linked theorems. The SVG files open directly offline.

## 1. A finite view of the threshold

![Four radii and three word lengths beside the zero orbit at depth 32](01-radius.svg)

Lowercase `a` and `b` turn clockwise by 72° about −1 and +1 respectively.
Uppercase reverses the turn. Start at zero, read left to right and test
the closed disk of the next letter before moving. Breadth-first search
keeps each endpoint once. A skipped inactive letter would only repeat
an endpoint. All counts include zero.

Write $\varphi=(1+\sqrt5)/2$. At both $r_*=\sqrt{79-46\varphi}$
and $R=\sqrt{3+\varphi}$ the first 48 layers contain 3,181 points
in total. The [critical-radius proof](../../proofs/critical-radius-n5.md)
distinguishes them. The orbit at $r_*$ is finite and the orbit at $R$
is infinite. The [local and global orbit classifications](../../proofs/physics-cloud.md)
describe a separate distinction above the transition.

## 2. Four scales in one orbit

![Fan A in place beside all six matched fans at equal printed scale](02-fans.svg)

Open the individual overlays for [A](02-fans.svg), [B](02-fan-B.svg),
[C](02-fan-C.svg), [D](02-fan-D.svg), [E](02-fan-E.svg) and
[F](02-fan-F.svg). The left panels share coordinates and scale.
The right panels preserve orientation but magnify the smaller fans.
Compare A and B. Their centers coincide and they use the same first
two tiles. They fill the remaining sectors differently and overlap.

Let $\zeta=e^{2\pi i/5}$ and $E=\zeta-\zeta^2$. The four entries
of a point are its coefficients in $1,\zeta,\zeta^2,\zeta^3$.
A ray endpoint is $c+v_i$ with $v_i=2E\varphi^{-k}(-\zeta^3)^i$.
An outer vertex is $c+v_i+v_j$. The [witness table](../../proofs/physics-rhombs.md)
gives all six center words and 20 pairs of radial and outer words.
[Rhomb.lean](../../../TDCSG/Physics/Rhomb.lean) proves `orbit_fans`.
The drawn edges represent tile sides. Each vertex has a path from zero,
which can leave the tile.

## 3. Reachable vertices with incompatible arrows

![Fan X at zero and the two possible red seam failures](03-control.svg)

Keep $r_*$, $k=1$ and $c=0$. The rays $4,5,8,1$ give angles
$36°,108°,108°,108°$. An even step increases the index by one and an
odd step decreases it by one, so only 2 and 3 can be central indices.
With 2 the red edge on ray 4 has one acute and one obtuse angle at zero.
With 3 the same obstruction moves to ray 5. This fails the local
matching test of [`unmatched_patch`](../../../TDCSG/Physics/Rhomb.lean)
despite every vertex lying in the same orbit as fan A.

### Control words

| Rays | Radial word | Radial tuple | Outer word | Outer tuple |
|---|---|---|---|---|
| 4,5 | `BABAA` | (−4,−2,0,−4) | `babABABABAbAA` | (−6,0,−2,−2) |
| 5,8 | `babaa` | (−2,2,−2,2) | `babABABa` | (−6,2,−6,0) |
| 8,1 | `babABABABAB` | (−4,0,−4,−2) | `babABABABAABAbb` | (−8,0,−6,−6) |
| 1,4 | `BABabababab` | (−4,0,−2,−4) | `BABababA` | (−8,−2,−2,−8) |

For a displacement $(a,b,c,d)$ put $u=ab+bc+cd$ and $v=ac+ad+bd$.
Its squared length is $a^2+b^2+c^2+d^2-u+(u-v)\varphi$.
The search compares this with $r_*^2$ by the sign of an integer
combination of $1$ and $\sqrt5$, squaring only after separating signs.

## 4. A transported boundary

![Six pulled-back circles and a close view of their intersection at p](04-pullback.svg)

The word `babABA` inverts the third chord branch `abaBAB`. It takes
$p=(2\varphi-3)E$ to $E$ at radius $R$. For a prefix $z\mapsto uz+b$,
the next test at center $c$ becomes a test at $(c-b)/u$ in the starting
plane. The squared distances from $p$ to the six centers in order are

$$41-25\varphi,\quad25-13\varphi,\quad11-5\varphi,\quad
5-3\varphi,\quad3+\varphi,\quad3+\varphi.$$

Thus two transported tests meet at equality even though $p$ is inside
both original disks. The green region has positive area. For the general
boundary formula and the extra work required to isolate one point, see
[returning words](../../proofs/physics-boundary.md).

## 5. The sign of a lifted return

![Five planar turns compared with a half turn of spin phase and three branch signs](05-spin.svg)

The pentagon joins successive samples of the word `aaaaa` from zero.
The gold semicircle uses its own phase coordinates. A full clockwise
turn contributes a factor of −1 in the continuously lifted frame.
The table concerns the three prescribed chord words, whose signs
multiply along the path. Choosing different lifts can change them.
See [spin transport](../../proofs/physics-spin.md) for the gauge and
measurement qualifications.

## 6. What a lost interval reveals

![Two cyclic registers and a seven-site erasure compared with an eight-site leak](06-records.svg)

The two [return records](../../proofs/physics-fibonacci.md) come from
successive differences of $\lfloor x+k/\varphi\rfloor$.
Cyclic shifts permute memory registers. Some shifts start with two zeros
and cannot be fresh disk records. Each column is superposed coherently.
For the longer code each bit is repeated $m$ times and the period is
doubled. The highlighted interval starts at the final site of block zero.
Extending it one site gives the distinguishing outcome
$0\,1^m0^m\,1$, shown for $m=3$.

The generator counts all cyclic windows for $1\le m\le12$, including
multiplicities, and checks that all shifted periods are distinct.
A surviving full period therefore identifies the row. Equal local
counts alone would miss that condition. The [quantum recovery proof](../../proofs/physics-code.md)
handles arbitrary positive $m$ and arbitrary logical amplitudes.

## 7. The order-seven comparison

![Two shifted folded walks and the containment of a small disk of offsets](07-seven.svg)

Each field plots shifted grid points, including step zero. The two
walks are shown separately because their projections nearly coincide.
The generator decodes both streams from [SevenClosePair.lean](../../../TDCSG/CriticalRadius/SevenClosePair.lean)
and checks every squared distance on the $2^{-62}$ grid before grouping
points by display pixel. The peaks occur at steps 19,402 and 19,403.
The right panel enlarges $|c-b|$ to show the inclusion. Here $R$ denotes
the model radius, $s$ the folded bound and $r$ the smaller physical
radius. The [error estimates and upper bound](../../proofs/physics-seven.md)
account for grid rounding. The exact critical radius remains open.

## 8. When two deleted bits matter

![The half-open chord and a comparison of signed floor and ceiling records](08-seam.svg)

Start at $-E$ and parametrize by $(2x-1)E$ with $0\le x<1$.
The background uses words of at most 32 letters. The highlighted returns
use the prescribed paths, which can be longer. The signed floor record
at zero differs from the limiting ceiling record only at sites −1 and 0.
Deleting both makes those two sequences indistinguishable in the closure.
Within the original half-open family every finite deletion still
determines the phase. This [classical uniqueness result](../../proofs/physics-fibonacci.md)
has different hypotheses from the quantum decoder in plate 6.

## 9. A final edge with two hidden disks

![Fan A traversed from corner 1 through 15 to the common vertex 17, beside the earlier disks covering the last two](09-exterior.svg)

Switch to the [exterior rule](../../proofs/physics-exterior.md). A letter
rotates only outside its closed disk. The colored points are the tests
transported back to the starting plane, with the common vertex placed at
zero. Plate 2 uses a different scale and orientation. The odd numbers
trace seven perimeter edges and one inward edge of fan A. Each pair of
successive odd numbers has an intervening even test along the dashed path.

The [46-letter replay](../../proofs/physics-hidden.md) uses 17 runs.
All 17 centers are distinct. After test 15 the word adds `bbbba`,
testing 16 at $2$ and 17 at $0$ in the displayed coordinates. Neither
new disk reaches the region where every previous letter rotates. Other
branches can behave differently. On an unbounded walk, strict records in
distance from the midpoint of the two generators expose new circles.

**Independent finite check at $R=\sqrt{3+\varphi}$.** The script pulls
back every letter and compares the full sequence with the fan coordinates,
including repeated tests within each run. For each final disk it then
works relative to that disk's center, in the basis $1,\zeta$. Each
coordinate has absolute value at most $R/\sin(72°)<3$ by projecting
perpendicular to the other basis vector. Start with the coefficient
square $[-3,3]^2$ split into unit cells.

A cell of side $1/n$ in this basis lies within $2/n$ of its first
corner. Discard it if that corner's squared distance from the target
center exceeds $R^2+10/n+4/n^2$, since $2R<5$. Accept the cell if
all four corners lie strictly inside a single earlier disk. Convexity
then covers the entire cell. Otherwise quarter it and repeat. The run
accepts 36 cells for disk 16 and 33 for disk 17, with none unresolved.

The check extends geometrically to larger radii. Move any point of the
larger closed disk radially inward to the closed disk of radius $R$,
leaving points already inside fixed. This moves it by at most $r-R$.
The nearer point is strictly within $R$ of some earlier center, so the
original point is strictly within $r$ of that same center.
The [formal proof](../../../TDCSG/Physics/HiddenExterior.lean) uses
angular bounds and covers every $r\ge R$.

## 10. Two closed loops and the seventh power

![Two counterclockwise fivefold loops, their seventh powers and the action on primitive fifth roots](10-orbit-determinants.svg)

The circles meet at the common start at zero. Five inverse turns
trace either loop. After a marker of exponent three, the binary
digit one and the ternary digit zero both make exponent seven.
The distinguished history has 35 letters in binary, and 70 in
ternary because its initial reading is the concatenation of both
loops. On fifth roots exponent seven multiplies residues by two.
The [loop proof](../../proofs/holonomy-loop-growth.md) verifies
legality and the power and clock laws. The [determinant guide](../../proofs/physics-orbit-determinants.md)
explains the separate role of the relative spin and the finite factors.

## 11. A repeated readout and a larger code

![Two fivefold histories, two repeated rows and the active branches of a qubit decoder](11-period-lift.svg)

One five-turn loop around each centre gives the chosen total
phase increment one modulo six. Repeating a period-three marker
preserves the two Schmidt weights and every recovery test on the
repeated subspace.
Allowing all six amplitudes makes the odd sector two-dimensional,
so one coherent decoder can recover a full-rank qubit. With equal
weights any such qubit has an input whose squared distance from
the repeated subspace is at least $1/2$.
[Proof and exact experiment](../../proofs/physics-period-lift.md) ·
[Independent review](../../proofs/referee-report-period-lift.md)

## 12. The winding triangle at tangency

![Magnified returns at tangency and the triangle giving reciprocal odd eigenvalues](12-tangent-spectrum.svg)

Use centres zero and one, radius $1/2$, logistic width $h=2^{-21}$
in squared radius and $N=8$. The curves show the levels $j/8$ of
the two logistic profiles for $1\le j\le6$. Coordinates near $1/2$
are magnified differently along the two axes. The points are computed
from the cyclic angle equations. Their winding labels give nearby
levels, so they need not lie exactly on the drawn intersections.

A left block followed by exchange of centres is one auxiliary step.
Two steps give the physical word. Each ordered pair in the triangle
has four choices of side labels, giving 84 marked returns on the
selected subsystem. The dark panel shows the 42 with equal sides
in the auxiliary coordinates. The highlighted pair exchanges labels
1 and 4. The [proof and experiment](../../proofs/physics-tangent-spectrum.md)
explain why the limiting triangle has alternating eigenvalue signs
and why a shortest-turn lift gives a different sign.

## 13. Which edge changed?

![An eight-bin signed triangle beside the quarter angle and recovery bounds](13-marked-returns.svg)

The rows give the source bin and the columns give the next bin.
Keep just the upper source side along the descending boundary of
the triangle. Allowing one extra side at A or B gives identical
signed totals and identical signed counts above the gold line at
every physical period. The unsigned second totals increase by
118 and 310 respectively. One more signed cut after row one
distinguishes them.

The white panel uses the original boundary rule. At four and eight
bins the quarter cut gives the same first two calibrated coefficients
and hence the same Dirichlet values. The two phases label the
first monomial of the residue pair. The error factors apply to
recovering an arbitrary bin profile from raw counts anchored at
bin one. The joint ranks use both unrestricted counts and counts
with a gate of the indicated width on the preceding bin.
[Proof and exact experiment](../../proofs/physics-marked-returns.md)

## 14. A first exit from four bins

![The first-hit walk beside its marked counts and reciprocal clocks](14-exit-walk.svg)

Start a fair walk at two on the interval from zero to eight.
Count only paths that touch an endpoint for the first time on
the final step. At lengths two, four and six the counts are
one, two and six. Each word of length $t$ weighs $2^{-t}$.
Summing over all lengths gives mean time $12$ and second
moment $296$. Half of each is the centered four-bin quarter
count at the corresponding physical period.

The walk gives another way to read the selected disk records.
The reciprocal clocks use a continuous exit time. Their Fourier
symmetry alone allows zeros off the critical line.
[Proof and experiment](../../proofs/holonomy-exit-walk.md) ·
[Eight-bin control](../../proofs/holonomy-exit-zero.md)

## 15. Four smooth orbits and a two-phase return

![Four finite smooth orbits beside the two marked paths of a ten-step return](15-square-lift.svg)

The squares at orders three and four have the same quarter turns and
zero turns. In the right panel the teal and rust paths start at sites
one and five. Read the signed letters from left to right. Both paths
return to their starting sites with phases $i$ and $-i$. The first
triangle shows a second way to keep a phase while fixing sites. Its
ringed vertex coincides with the center of the right twist and takes
an irrational half-angle turn.
[Signed words and code tests](../../proofs/smoothing-square-lift.md) ·
[Independent review](../../proofs/referee-report-square-lift.md)

## 16. First passage for random twists

![A random orbit beside the discounted first-hit argument and passage counts](16-random-twist.svg)

The left panel shows every 29th position of a single 39,611-letter
word, starting at $(0.41,0.36)$. The turns are positive, of logistic
orders three and four about centers zero and one. The dashed curve
is the level $u=7$. A crossing can fall between plotted points.
The script checks every step and the starting position.

For each level the table gives the fraction of 256 words taking
longer than the finite drift integral to reach it. The equal-rate
sample has 105 such words at level seven. The second system changes
the decay rate at center one from $1/2$ to $3/4$ and has 89.
The limiting exponential law uses a high-level clock. At these
test levels the leading approximation to that clock can differ
substantially from the finite integral.
[Passage, shape and occupation](../../proofs/smoothing-random-extremes.md) ·
[Independent review](../../proofs/referee-report-random-extremes.md)

## 17. Two selections on one walk

![A pentagon in a fivefold orbit beside two six-site records with the same distances](17-heat-records.svg)

The left panel starts at $0.35+0.8i$ with four clockwise left turns
at radius $2.7$. The gold marks show the starting point and four
successors. Each blue or teal dot follows an active turn among the
next 3,200 letter choices. There are 2,196 such turns.

The right panel uses a separate fivefold walk at radius $22$. Here
$A,B$ label the left and right centers and **both turns are clockwise**.
Start at tick zero. Each block $ABBBB$ advances one tick. Each row
selects six ticks. The fifteen distances agree even though neither
translation nor reflection matches the rows. A cyclic trace keeps
track of which edges meet. At the unique positive inverse width where
the third traces agree, the fourth trace is smaller for row A.
[Proof and experiment](../../proofs/physics-heat-records.md) ·
[Independent review](../../proofs/referee-report-heat-records.md)

## 18. One edge and the multiplication table

![A clockwise sevenfold left orbit beside its binary disk record and the stride-three multiplication matrix](18-pulse.svg)

Observe the right-membership bit while applying only clockwise left
turns at radius two. Sites 1, 2 and 3 are inside, and the rise is at
tick 1. The highlighted column 2 of $H_3$ matches column 6 of $H_1$
at row 2. This puts the nonzero entry of column 2 of $P_3$ in row 6.
The stride-three permutation cycles all six nonzero labels, so its
determinant is $-1$. The sign row includes the singular stride zero.
[Proof and experiment](../../proofs/physics-pulse.md) ·
[Independent review](../../proofs/referee-report-pulse.md)

## 19. Two reflected loss disks

![Fivefold row centres and two reflected disks beside the recovery channels](19-hidden-location.svg)

The left panel superposes the row centres and the hardware offsets
in the same coordinates. Some offset rings coincide with centre
markers. Each disk deletes 17 offsets. The gold triple has a
constant lost string on each route, even after restoring the two
red contacts. With the route held coherently, reversing one erased
port list lets the triple and its negative share a six-dimensional
code. The error column uses a separate, fixed pair of rows. On
that pair, keeping the route coherent in lexicographic order halves
the optimal half diamond error.
[Channels and held-out test](../../proofs/physics-hidden-location.md) ·
[Independent review](../../proofs/referee-report-jet-location-duration.md)

## 20. A six-edge test

![Cyclic and Klein four tables with a shared-index test on four vertices](20-tetrahedron.svg)

Read the four corners in the order $x,y,z,w$ shown on the right.
Both main diagonals in the outlined squares read $0,0$. The other
diagonal reads $1,3$ in the cyclic table and $1,1$ in the Klein
table. A matching rectangle contributes four orders, one for each
choice of first corner. Add 16 assignments with all corners equal.
Dividing by 16 gives two and four, unchanged when every cell has the
same number of copies. The [proof](../../proofs/physics-tetrahedron.md)
explains how random powers of signed disk words realize each move.
The [independent review](../../proofs/referee-report-tetrahedron.md)
checks the counts and the scope of the six-edge minimum.

## 21. Exact memory after two reflected losses

![The training crop, its two relative loss masks and exact dimensions for seven crops](21-loss-circulation.svg)

The gold centres give nine distinct physical inputs with the same two
lost words. The table gives the exact logical dimensions for a classical
choice of route, with or without the route flag. Each announced marker
is copied to receiver and environment. The two late crops contain
repeated bare words, some split into different inputs by an announcement.
[Proof and exact crop data](../../proofs/physics-loss-circulation.md) ·
[Independent review](../../proofs/referee-report-thermal-loss.md)

## 22. One shared radius and a single opening

![The 312 marked targets and the first escape from a forty-site orbit](fivefold-opening.svg)

The dark field draws one segment per link in a rooted tree. Each
segment represents a [checked word of up to twelve turns](../../proofs/walls-target-tree.md).
The intermediate points can lie far from that segment. On the right,
begin at the highlighted pin and exclude boundary contacts. Exactly
forty sites are accessible. Including the unique contact on the left
rim lets the seventh turn of a [103-turn route](../../proofs/walls-pin-germ.md)
leave the finite set.

## 23. A change the duration misses

![A pair of phase intervals first meeting at one point and the ten duration bands](drift-bands.svg)

In the left panel a column shows the starting phases that give a hit
at its tick. The highlighted intervals for ticks 0 and 37 first touch
at drift $24/925$. The closed test includes that phase. On the right,
three changes in the [sets of possible words](../../proofs/smoothing-drift-bands.md)
leave the minimum sufficient duration unchanged. Open circles exclude
an endpoint and filled circles include it.

## 24. How many sites certify one turn?

![Two pentagons and a rim exit beside the eight-site certificate](fivefold-necklace-exit.svg)

The two shared corners leave eight sites. At $S=2\sqrt{4-\sqrt5}$
a closed left turn reaches $z$ from $x$. To certify that no cheaper
path exists, every finite barrier from $x$ must contain all eight
sites. From $z$ no finite barrier suffices. At higher endpoint prices
a single site always suffices in at least one orientation.
[Sharp bounds](../../proofs/walls-finite-cut.md)

## 25. Two crossings of the same pair of readings

![Difference of principal readings at levels 105 and 22 beside exact signs](exceptional-crossings.svg)

The principal reading $P_N(r)$ adds $r^k$ over positive integers $k$
coprime to $N$. Inclusion and exclusion give the ten terms on the
right. A separate exact sign change in each shaded interval gives at
least two distinct weights where the levels tie. The curve on the left
uses samples. The [existence proof](../../../scripts/continuation/ExceptionalReading.lean)
uses rational endpoints and continuity. A separate
[coefficient certificate](../../../scripts/reviews/PrimeReadingsReview.lean)
narrows the first bracket to $(0.88,0.89)$ and rules out all further
ties in $(0,1)$.

## 26. When the second question depends on the first

![Six chart crops, three marked probes and an adaptive parity tree](window-adaptive.svg)

Number the offsets from zero to five. The first site is occupied
on rows 1, 2 and 3. On those rows the second probe singles out
row 2. On the remaining rows the third probe singles out row 5.
Two questions therefore decide parity. Two fixed sites can detect
at most four changes in the ordered list, while parity changes
five times. [Proof and decision rule](../../proofs/walls-adaptive-readout.md)

## 27. When two private sites reveal a letter

![Two occupation patterns and the change from point contact to a lens](window-joint.svg)

Read the internal sites zero and five. In this swapped area code
neither bit alone reveals the state. Both hits together identify
the second logical basis letter with no false positives. The
diagram shows a single offset and the full regions used to compute
the two probabilities. Either letter can miss. Compare the
[unique pair at four](../../proofs/inverse-plates.md) and the
[area calculation](../../proofs/physics-two-sites.md).

For plates 26 and 27, the [Lean generator](../../../scripts/plates/WindowPlate.lean)
checks all eight crops and compares both SVGs byte for byte. See
the [coordinate guide](../../proofs/window-plates.md).

~~~sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/WindowPlate.lean --check
~~~

## 28. One occurrence with limiting frequency zero

![Two crops at radii four and four and a half, beside the contact and the lens](correlation-marker.svg)

At radius four, only one anchor in this entire chart carries the
ordered pair. At radius four and a half, seven complete pairs fit
in the pictured crop. The physical placement on the right explains
the change in the limiting fraction. A point has area zero and
the lens has positive area. [Uniform frequency theorem](../../proofs/walls-patch-frequency.md)

## 29. A distant pair selects a radius

![Two registered fields, with a magnified view of the smaller overlap and the posterior probability](correlation-lens.svg)

The longer chord misses the radius-four sector and leaves a thin
lens in the radius-five sector. For the two uniform states in this
example, a joint hit identifies the latter with certainty. Its
probability on that state is positive and at most one ninth.
[Confidence for arbitrary qubit encodings](../../proofs/physics-lens-projector.md)

The [coordinate guide](../../proofs/correlation-plates.md) explains
the two planes and the difference between a link in the crop and
an anchor counted in a frequency. Reproduce both figures with the
[Lean generator](../../../scripts/plates/CorrelationPlate.lean).

~~~sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/CorrelationPlate.lean --check
~~~

## Reproduce and inspect

From the repository root, use the pinned Lean toolchain. The
[generator](../../../scripts/plates/PhysicsPlates.lean) imports only `Std` and
writes the fourteen SVGs for plates 1–9, including the fan overlays. It reads the rhomb witness table and the
order-seven certificate directly, so keep their relative paths intact.

```sh
lean --run scripts/plates/PhysicsPlates.lean
git diff --exit-code -- 'notes/figures/physics/*.svg'
```

Check the recorded central indices $1,1,2,2,1,4$ and the empty list for X.
Compare the two middle rows of plate 1, the last two tight contacts in
plate 4 and the two peak indices in plate 7 with the run. A clean diff
checks regeneration on the same toolchain and platform. Neither the
image nor a clean diff substitutes for the individual Lean proofs.

Plate 10 is a standalone diagram. Reproduce the data it illustrates
with the separate exact experiment, which writes no SVG files. The
expected results are 22,224 pointed paths and 3,504 primitive cycles
in binary, and 16,004 pointed paths and 3,556 primitive cycles in
ternary, with the respective weight cutoffs 256 and 81.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/OrbitDeterminants.lean
```

Plate 11 has its own generator. Use the command below to check the
stored SVG byte for byte. Omit `--check` to regenerate the plate.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/PeriodLift.lean --check
```

For plate 12 the [script](../../../scripts/physics/TangentSpectrum.lean)
checks 288 exact volume brackets, 144 signed traces, 80 leading
coefficients, 88 numerical cycle replays and the stored SVG.
Omit `--check` to regenerate the plate.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/TangentSpectrum.lean --check
```

For plate 13 the [script](../../../scripts/physics/MarkedReturns.lean)
compares the quarter cuts through degree 12, checks the angle
choices, changed edges, gate ranks and raw inverse errors, and
compares the stored SVG. Omit `--check` to regenerate it.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/MarkedReturns.lean --check
```

For plate 14 the [walk script](../../../scripts/continuation/ExitWalk.lean)
checks marked counts and hitting times, refinement, one-bit
measurements, the eight-bin divisibility test, sine tables and
the stored SVG. Omit `--check` to regenerate it. The separate
[zero script](../../../scripts/continuation/ExitClockZero.lean) checks the
finite arithmetic used in the eight-bin zero certificate.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/continuation/ExitWalk.lean --check
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/continuation/ExitClockZero.lean --check
```

For plate 15 the [script](../../../scripts/smoothing/SquareLift.lean) checks the
finite group sizes and diagonal phase constraints, then searches for
the first occurrence of every opposite quarter-phase pair. It checks
all four fixed orientation choices and the separate alphabet with
both signs. Omit `--check` to regenerate the SVG.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/SquareLift.lean --check
```

For plate 16 the [script](../../../scripts/smoothing/RandomExtremes.lean)
checks the contour brackets, quadrature refinement, ordering of
first crossings and exact SVG text. Use the pinned Lean toolchain.
The native build below keeps sine and cosine separate and avoids
combining products with sums. Small differences in math libraries or
rounding can change an entire path with the same letter sequence.
Omit `--check` to write the SVG.

```sh
d=$(mktemp -d .lake/random-plate.XXXXXXXX)
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lean -c "$d/plate.c" scripts/smoothing/RandomExtremes.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 leanc -O3 -ffp-contract=off -fno-builtin-sin -fno-builtin-cos "$d/plate.c" -o "$d/plate"
caffeinate -i "$d/plate" --check
```

For plate 17 the [script](../../../scripts/physics/HeatRecords.lean) checks
the integer cycle counts, crossing bracket, fourth-trace interval,
vacuum test and all 576 oriented shifts of the order-24 example.
It also replays the two walks numerically and compares the SVG
byte for byte.
Omit `--check` to regenerate it.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/HeatRecords.lean --check
```

For plate 18 the [script](../../../scripts/physics/Pulse.lean) replays the
clockwise placements, computes the stride matrices and their finite
determinant controls, and compares the stored SVG byte for byte.
Omit `--check` to regenerate it.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/Pulse.lean --check
```

For plate 19 the [crop script](../../../scripts/physics/HiddenLocation.lean)
checks both windows, route identification, erased-word counts,
phase announcements and predictions on the 873 original offsets.
The [plate script](../../../scripts/plates/HiddenLocationPlate.lean)
compares the SVG byte for byte. Omit `--check` to regenerate it.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/HiddenLocation.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/HiddenLocationPlate.lean --check
```

For plate 20 the [counting script](../../../scripts/physics/Tetrahedron.lean)
checks all 4,096 simple graphs on four labelled vertices with each
edge absent or assigned one of three colours. It also counts
rectangles and the units in each cell at modulus 510510. Run the
[plate generator](../../../scripts/plates/TetrahedronPlate.lean) without
`--check` to regenerate the SVG.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.TetrahedronDisk
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/Tetrahedron.lean --check
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/TetrahedronPlate.lean --check
```

For plate 21 the [crop script](../../../scripts/physics/LossCirculation.lean)
checks the weighted deletion order, a maximum-cell witness and the
packed route images for each crop and announcement. The [plate script](../../../scripts/plates/LossCirculationPlate.lean)
compares the SVG byte for byte. Omit `--check` to regenerate it.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/LossCirculation.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/LossCirculationPlate.lean --check
```

### Paired loss and registered period

[Paired loss](paired-loss.svg) uses the same 20 sites in both codes.
Each shaded group supports one uniform vector. After reversal the
alternate ten-vector code fails 16 scalar Gram-entry checks, compared
with 36 for the [lexicographic pairing](../../../scripts/walls/MarkerAnnuli.lean).
The nine-vector code passes. The crop and these counts are finite
computations. [Registered period](registered-period.svg) matches the
starting angles on the left and permits independent phases on the right.
[Lean](../../../TDCSG/Smoothing/RegisteredPeriod.lean) proves the common
least period and the separation at 34 scheduled ticks.

The [generator](../../../scripts/plates/ObservationPlate.lean) rounds plotted
coordinates only. Use `--plate` to regenerate both SVGs or check the
data and exact bytes with

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.LossCirculationData TDCSG.Physics.PairedLoss TDCSG.Smoothing.RegisteredPeriod
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/ObservationPlate.lean --check
```

For plates 22 and 23 the [generator](../../../scripts/plates/OpeningPlate.lean)
checks the strict sites and selected clock comparisons. Use `--plate`
to regenerate both figures. To compare the saved files byte for byte, run

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG.Walls.TargetTree TDCSG.Smoothing.DriftBands
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/OpeningPlate.lean --check
```

For plates 24 and 25 the [generator](../../../scripts/plates/SeparationPlate.lean)
checks the eight positions, the rim exit, both budgets and the four
signs. Use `--plate` to regenerate both figures, or compare them
byte for byte with

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG.Walls.FiniteCut TDCSG.Continuation.ExceptionalReading
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/SeparationPlate.lean --check
```
