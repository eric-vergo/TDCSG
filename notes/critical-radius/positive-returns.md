# Positive returns and critical-radius algebraicity

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

A finite family of positive return words can certify that a critical radius
is algebraic. Here positive means that one real-valued additive function
$h$ is strictly increased by every chosen return. If every point of a
nonempty set has such an orbit move inside the set, each point has an
infinite orbit. Otherwise $h$ has a maximum among the finitely many points
of that orbit in the set, where another return would increase it.
[Maximum argument](../../TDCSG/CriticalRadius/PositiveReturns.lean)

## Intervals and a single walk

Use the chart $x\mapsto V(x+iy)$ with nonzero algebraic scale $V$ and real
height $y$. Suppose finitely many active words return every point of
$(A,B)$ to $[a,b]$, with $A<a\le b<B$, and every return increases $h(x)$.
Then the critical radius is algebraic over $\mathbb Q$. The height and all
interval endpoints may be arbitrary reals. The theorem allows ordinary
words with inactive letters. For a family of translating words there is
also a direct criterion expressed as positivity of every displacement.
[Interval theorems](../../TDCSG/CriticalRadius/PositiveReturns.lean)

To reduce ordinary words to translations, keep the active sublist at each
point. There are finitely many sublists and each acts as a global affine
isometry at that point. On a line, a nontranslating sublist has at most one
chart-to-chart pair or acts as $x\mapsto t-x$ on its chart-to-chart pairs.
In the latter case an increase requires $2h(x)<h(t)$, which gives a finite
uniform upper bound over those sublists. The two outer parts of the
interval supply positive $h$ increments in opposite physical directions.
Rational multiples of two such opposite directions give arbitrarily small
positive increments with a fixed positive lower bound under $h$. Taking
integer multiples makes $h$ arbitrarily large on every open subinterval.
Only translations supply the increasing returns at those large values.
Their finitely many closed validity sets then cover the open interval.
[Active sublists and dense high values](../../TDCSG/CriticalRadius/PositiveReturns.lean)

Each word's positive tests pull back to closed disks with algebraic
centres. If the chart radius were transcendental, the line-motion theorem
provides a common transverse direction in which finite valid test sets
transfer locally to strict tests. Start with a compact interval strictly
between $[a,b]$ and $(A,B)$. The margin keeps every transported return
inside the compact interval. Compactness gives a single moved line and a
single smaller radius on which the positive returns work. The maximum
argument then contradicts criticality.
[Line motion](../../TDCSG/CriticalRadius/LineContacts.lean) ·
[Return cover persistence](../../TDCSG/CriticalRadius/LineReturnMotion.lean)

One walk with a finite word alphabet already supplies such a witness if
its chart visits are dense in $(A,B)$ and each returns to $[a,b]$ in a
bounded number of steps. For the lag criterion, require $h$ to be strictly
increasing between any two visits in $(A,B)$ separated by more than some
fixed number of steps. The walk may leave the chart between visits.
Iterate the bounded return until successive visits are far enough apart
for the order condition. The resulting subsequence uses finitely many
blocks of words. Two occurrences of the same active sublist with the same
strict additive order of both inputs and outputs have the same
displacement, by preservation of distance on the line. Thus the positive
increments along the subsequence have a positive minimum. This makes
$h$ diverge on the subsequence and the lag condition then makes it diverge
along the chart visits in $(A,B)$. Their high-value tails remain dense
there, and the dense-high-values criterion applies. The physical
evaluation of a switch walk has a finite word alphabet because each switch
uses one exponent modulo $n$ and two disk labels.
[Single-walk and switch-walk theorems](../../TDCSG/CriticalRadius/PositiveWalk.lean)

## One-sided germs

A one-sided germ retains the moves that remain available under all sufficiently
small shifts from one direction. In a parallel slice system its windows are
half-open, with the endpoint in the direction of travel excluded. A finite
germ path gives one physical word valid for all sufficiently small shifts on
that side. A positive return to a common interior interval on each side of
every starting phase forces critical-radius algebraicity. The two sides may
use different words. More generally it suffices to cover a dense set with
finitely many choices in each punctured neighborhood. Closed disk tests and
compactness give a finite return cover on a smaller interval.
[Germ paths](../../TDCSG/CriticalRadius/IntervalGerm.lean) ·
[Positive return criterion](../../TDCSG/CriticalRadius/ReturnGerm.lean)

Suppose an infinite switch walk at a transcendental critical radius lies on
finitely many parallel slices with algebraic direction. Its interval system
has an infinite component whose vertices avoid window endpoints. On an open
interval in one slice closure, both germs at every phase have the same slice
closures as that component on every label. For each additive height and each
strictly interior open return interval, some germ visits the return interval
infinitely often with heights at most its starting height. Finitely many
displacements return every vertex of this germ to the interval, which bounds
the height on the whole germ. A limit of phases with heights approaching the
supremum gives a germ with the same slice closures whose root maximizes the
height across the component, even with a separate additive constant for each
label. This maximizing root may belong to a different germ. The conclusion
is conditional on the parallel slice walk and transcendence assumptions.
[Uniform returns and maximizing germs](../../TDCSG/CriticalRadius/IntervalGermReturns.lean) ·
[Parallel slice theorem](../../TDCSG/CriticalRadius/ParallelGerm.lean)

## Disks, isolation, and spin phases

In the plane, suppose finitely many active translating words return
every point of a closed disk to a strictly smaller concentric disk, with
$h(d)>0$ for every displacement $d$. At a transcendental radius, three
distinct algebraic test centres cannot be equidistant contacts at any
phase. Moving a phase slightly away from its at most two contacts lets a
nearby cover word transfer back with strict tests. The space between the
two disks keeps the translated points within an intermediate disk.
Compactness again supplies a common smaller radius, contradicting
criticality. The disk criterion assumes global translating words.
[Disk motion](../../TDCSG/CriticalRadius/PlaneReturnMotion.lean) ·
[Disk algebraicity](../../TDCSG/CriticalRadius/PlaneReturns.lean)

At the critical radius the disk cover also gives a finitely isolated seed
with an infinite orbit. If every seed admitted arbitrarily close
perturbations avoiding the contacts of its active words, the same
smaller-radius proof would apply. Choose a seed where avoidance fails
and keep the finitely many positive tests of its active words. A second
seed passing all those tests would allow a small perturbation directly
away from it, which would move outside every contact disk by strict
convexity. Hence the tests isolate the original seed. This gives
$r_c(n)\in J_n$, the infinite-orbit isolation radii.
[Finite isolation](../../TDCSG/Family/PlaneReturnIsolation.lean) ·
[Isolation radii](isolation-radii.md)

The proper-height criterion uses a finitely covered subgroup with an
integer homomorphism that has finite intersections of bounded height and
bounded physical norm. Positive returns use a real additive function
whose image may be dense and whose kernel may contain infinitely many
bounded displacements. The return cover supplies the recurrence needed
for the maximum argument. Spin contacts have a separate arithmetic
condition. A nonsign kernel spin phase forces $n^2r^2/4$ to be an
algebraic integer. At order five the finitely isolated infinite-orbit
seed coexists with a kernel consisting only of signs.
[Proper heights](strip-persistence.md) · [Spin contacts](spin-family.md)
