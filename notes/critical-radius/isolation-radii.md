# Radii with finitely isolated points

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

For matching integer order $n$ and common radius $r$, a disk test asks whether
$gp$ lies in one of the two closed disks, where $g$ is an element of the
two-disk permutation group. A point is **finitely isolated** if there is a
finite list of these tests whose answers at that point single it out in the
entire plane. Write $A_n$ for the set of positive radii with a finitely
isolated point, and $J_n$ for the radii with a finitely isolated point whose
orbit is infinite. The Lean names are **isolatedRadii** and
**infiniteIsolationRadii**.
[Finite tests](../../TDCSG/Family/FiniteTests.lean) · [Isolation radii](../../TDCSG/Family/IsolationSpectrum.lean) · [Isolation in infinite orbits](../../TDCSG/Family/InfiniteIsolation.lean)

## What the two sets say about the threshold

Suppose the order admits an infinite group and write $r_c$ for its attained
critical radius. The set $A_n$ is finite up to every fixed cutoff strictly
below $r_c$. Its left and right accumulation sets both equal $[r_c,\infty)$. In particular there are points of $A_n$ strictly below $r_c$
arbitrarily close to it. The set $J_n$ is contained in $[r_c,\infty)$, is
dense in $(r_c,\infty)$, and has infimum $r_c$. Every member of $J_n$ is
algebraic over $\mathbb Q$, so $J_n$ is countable. The algebraicity result
also applies to $A_n$ at nonzero orders.
[Finite cutoffs](../../TDCSG/Family/FiniteIsolatedRadii.lean) · [One-sided accumulation](../../TDCSG/Family/IsolationSpectrum.lean) · [Density and infimum](../../TDCSG/Family/InfiniteIsolation.lean)

At orders $5,8,10,12$, the critical radius is the minimum of $J_n$.
Membership of the critical radius in $J_n$ is open in the other orders
with a threshold. Those orders are the remaining $n\ge7$. For orders
$2,3,4,6$ every group is finite, $J_n$ is empty, and $A_n$ has no finite
accumulation points. Orders zero and one act trivially. There the identity
tests alone are available, and the disks meet in a unique point exactly
at tangency, $r=1$. Every other nonempty answer class contains more than
one point, so $A_n=\{1\}$ and $J_n$ is empty at these trivial orders.
[Orders admitting infinitude](../../TDCSG/CriticalRadius/Nonempty.lean) · [Critical isolation examples](../../TDCSG/Family/IsolatedOrbits.lean)

Pairwise separation at the critical radius says that for each infinite-orbit
point $p$ and each $q\ne p$, some test distinguishes them. The test may depend
on $q$. Finite isolation asks for a single finite list that works for all
$q$ at once. At a transcendental radius any finite list of answers is shared
by distinct points arbitrarily close to its seed, which explains why the
finite condition can prove algebraicity and why the threshold descriptions
above leave the general algebraicity question open.
[Pairwise separation](../../TDCSG/Family/Separation.lean) · [Finite isolation and algebraicity](../../TDCSG/Family/FiniteTests.lean)

An infinite-range switch walk at the critical radius forces that radius
to be the minimum of $J_n$ if finitely many translates of a dense subgroup
with a proper integer height cover its pulled-back centres. Strip persistence gives a
source with unbounded reach and finitely many reachable boundary contacts
that determine its phase. The paths to those contacts supply the positive
disk tests that isolate the corresponding physical point in its infinite
orbit. Whether such a walk exists at the critical radius remains open
at the orders admitting dense coset walks.
[Reachable isolating contacts](../../TDCSG/Family/StripIsolation.lean) · [Critical dense coset walks](../../TDCSG/Family/DenseIsolation.lean) · [Order classification and obstructions](dense-coset-walks.md)

A separate written proof outside Lean gives the same minimum when the
positions on one layer of a minimal recurrent family of limits of strict
switch tree paths have planar interior.
[Critical switch trees](critical-tree-words.md)

## From a word to an isolated point

Follow a word with all its turns active. Before each turn, the preceding
global rotations act by an affine isometry. Pulling the centre of the next
disk back by that isometry expresses validity as a disk test at a fixed
centre. The initial seeds where the word is valid therefore form an
intersection of finitely many closed disks of the same radius. The least
feasible radius is attained because for a nonempty word the first disk
bounds the seeds. If distinct seeds work at radius $r$, their midpoint works
at $\sqrt{r^2-d^2/4}$, where $d$ is their separation. This follows from the
parallelogram identity at each turn, since the previous turns preserve the
separation. At a positive least feasible radius there is consequently a
unique seed. The tests along the prefixes of the word isolate it.
[Word validity and the midpoint inequality](../../TDCSG/Family/WordIsolation.lean)

When the group is finite, only finitely many affine frames are reachable
across all seeds. For a fixed seed, the orbit is finite and hence separated
by a positive gap from every closed gate it misses. A nearby seed can only
reach frames already reachable from the fixed seed. Compactness of the two
disks makes finitely many such neighbourhoods suffice, and outside the
disks only the identity frame occurs. Pulling both physical centres back
by every frame gives a finite set of test centres that works throughout
the smaller radii. If those tests isolate a seed, the radius must be
the least enclosing radius of the active subset of centres. Otherwise
one can move the seed slightly toward a centre of a smaller enclosing
disk, preserving every active and inactive answer. There are only
finitely many subsets and therefore only finitely many isolation radii
up to the finite-group cutoff. Finite-group radii also have a finite
group slightly to their right, giving a whole neighbourhood with no
other isolation radius.
[Reachable frames across all seeds](../../TDCSG/Family/FrameSet.lean) · [Finite isolation radii](../../TDCSG/Family/FiniteIsolatedRadii.lean) · [Local finiteness](../../TDCSG/Family/IsolationSpectrum.lean)

If a radius $r$ gives an infinite group, some seed has an infinite strict
orbit, meaning the union of its orbits at radii $b<r$. Those smaller
radii must collectively reach infinitely many frames. For any finite-group
radius $a<r$, choose one of those frames outside the finite frame set at
$a$. A word realizing it is infeasible at every seed at $a$ but works at
some $b<r$. Its least feasible radius gives a point of $A_n$ strictly
between $a$ and $r$. This yields accumulation from below at $r_c$.
[Infinite strict orbits](../../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean) · [A word between finite and infinite radii](../../TDCSG/Family/FrameSet.lean)

For accumulation from above, two close reachable frames with the same
rotation factor give a valid word whose global action is a small nonzero
translation. Repeating the word eventually fails at a fixed radius because
its starting points drift outside the first disk. The first infeasible
repetition becomes feasible after increasing the radius by at most the
translation length. A least feasible radius therefore gives an element
of $A_n$ arbitrarily close above the original infinite-group radius.
Together with accumulation from below at $r_c$, this gives both directions
of accumulation on $[r_c,\infty)$.
[Small translation words](../../TDCSG/Family/ShiftWord.lean) · [Repetition](../../TDCSG/Family/RepeatWord.lean) · [Accumulation](../../TDCSG/Family/IsolationSpectrum.lean)

## Keeping an infinite orbit at the isolated seed

A small translation word can carry an orbit certificate. Take a small
frame tile at the critical radius. It consists of three shifts given by
pairs of reachable frames, with a third displacement of infinite order
modulo the integer span of the two sides. Have the word visit and undo
each of the six frame paths, then translate by a nonzero side. For any
seed at which this word is active, its six paths realize the same tile.
If the two side lengths are below $\varepsilon$, the tile forces an
infinite orbit after increasing the radius by at most $4\varepsilon$.
The full translation word is valid at $s=r_c+\varepsilon$.
[Frame tiles](../../TDCSG/CriticalRadius/FrameTile.lean) · [Translation word with a tile](../../TDCSG/Family/TileWord.lean)

Given an interval $(a,b)$ strictly above $r_c$, choose $\varepsilon$
small enough that $s<a$ and the translation length is smaller than $b-a$.
Take the first odd repetition of the word infeasible at $a$. Its least
feasible radius $t$ lies in $(a,b)$ and has a finitely isolated seed. If
that repetition has $2k+1$ copies and translation $v$, then $k|v|>a-s$.
Otherwise centring the copies on the original seed would make the
repetition valid at $a$. At radius $t$ the first and last copy start
$2k|v|$ apart. The midpoint is the start of the middle copy and belongs
to the isolated seed's orbit, so it is finitely isolated too. The midpoint
inequality makes the single word valid there at radius at most
$\sqrt{t^2-(a-s)^2}$. For sufficiently small $\varepsilon$ the margin to
$t$ is larger than $4\varepsilon$. The tile then gives an infinite orbit at
$t$ itself. Thus $t\in J_n$, which proves density without requiring the
critical radius itself to have a finitely isolated point.
[Isolation along an orbit](../../TDCSG/Family/IsolatedOrbits.lean) · [Middle-copy validity margin](../../TDCSG/Family/RepeatCenter.lean) · [Density of infinite-orbit isolation radii](../../TDCSG/Family/InfiniteIsolation.lean)

## Critical examples and a further question

The finite isolation certificates for orders five and ten use the chord
translation words of Eric Vergo and Claude, also credited to OpenAI
GPT-6.2 Astra in the fivefold chord module. The orders eight and twelve
use the boundary seeds of Eric Vergo and Claude and the exact antipodal
return words in the Family isolation certificates, credited to Eric Vergo,
OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol. The four certificates reduce
uniqueness to two antipodal closed-disk tests, with the prefix
tests keeping the words active. At every point of each resulting infinite
orbit, transporting the finite tests gives finite isolation again.
[Fivefold chord words](../../TDCSG/CriticalRadius/Five/Chord.lean) · [Tenfold chord words](../../TDCSG/CriticalRadius/Ten.lean) · [Eightfold seed](../../TDCSG/CriticalRadius/Eight.lean) · [Twelvefold seed](../../TDCSG/CriticalRadius/Twelve.lean) · [Exact isolation certificates](../../TDCSG/Family/IsolatedExamples.lean)

If finite isolation fails at a critical radius, could the odd and even
orders behave differently in the spin projection? The opposite choice
of determinant-one lift changes the order-$n$ return at odd orders and
preserves its sign at even orders. Whether that distinction yields a
different restriction on the projection kernel when every finite list
leaves a seed ambiguous is open.
[Continuous lifts and parity](../../TDCSG/Family/SpinPath.lean) · [Spin-family context](spin-family.md)
