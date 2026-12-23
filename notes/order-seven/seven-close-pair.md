# A strict upper bound for the order-seven critical radius

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Lean constructs an infinite algebraic slice walk and a dense coset walk
at physical radius $1.623576492$, giving
$$
r_c(7)\le 1.623576492 < 1.6235766 < \texttt{Seven.candidate}
= 1.62357803128285\ldots.
$$
[Centering the same words](../proofs/physics-seven.md) gives the stronger bound
$r_c(7)\le 1.623576155885$.
The [rotation-centre certificate](../../TDCSG/CriticalRadius/RotationCentresSeven.lean)
fits a model of radius $1.623576156$ at $B=1.623576155884372$.
It proves infinitude at zero at $B$ and the all-phase placement
result for irrational real field slopes in $(0,1)$ at every $s>B$.

The same pair of folded words transfers a chord from radius $29$ and a
dense coset walk from radius $13$, both via $1.62361$. The dense coset
walk gives a physical orbit closure containing an open ball of points
with infinite orbits. The exact critical radius, its algebraicity,
and the existence of either kind of walk there remain open. The
published numerical estimate $1.623574$ is approximate.
[Lean transfers and upper bound](../../TDCSG/CriticalRadius/SevenChordCopy.lean) ·
[Algebraic slice walks](../critical-radius/interval-slices.md) ·
[Dense coset walks and orbit closure](../critical-radius/dense-coset-walks.md) ·
[Origin thresholds and search estimates](seven-candidate.md)

## From two endpoints to a scaled orbit

Put $\zeta=\exp(2\pi i/7)$. A folded switch with digit $k$ maps
$z$ to $\zeta^k-z$. A word is valid in a folded disk if the start, the end
and every intermediate point lie in the disk. The conversion to physical
coordinates on the left disk is $z\mapsto 2z-1$, so physical radius $r$
gives folded radius $r/2$.
[Folded walks](../../TDCSG/CriticalRadius/FoldedWalk.lean)

The two words start at $\zeta^6/2$ and $\zeta/2$ and have lengths $58{,}470$
and $59{,}472$. Write $P$ and $Q$ for their exact folded endpoints.
Each word has even length, so adding an offset to its start adds the same
offset to its endpoint. For a seed with folded coordinate $1/2+x$, apply
each initial rotation to the whole seed. The two endpoints as functions of
$x$ then have the forms
$$
P+\zeta^6 x,\qquad Q+\zeta x.
$$
Following the first word and reversing the second relates $x$ to the
offset $y$ for which these endpoints agree. Solving the equality gives
$$
y=c+\zeta^5(x-c),\qquad c=\frac{P-Q}{\zeta-\zeta^6}.
$$
Four repetitions give the clockwise turn by $\zeta^{-1}$ about $c$.
The positive endpoint gap makes $c\ne0$. Both endpoints are obtained
from algebraic starts by switches with algebraic coefficients, so $c$
is algebraic as well.

Each folded step can be realized on its whole valid domain by a fixed
physical group permutation followed by negation. Conjugating by
negation interchanges the two disk generators and preserves group
membership. Composing the step realizations through a fixed even word
cancels the negation factors, giving one permutation for all starts
where the word is valid. Including the initial rotation gives fixed
permutations $g_W$ and $g_V$ for the two words. In the physical
coordinate $2x$, the permutation $g_V^{-1}g_W$ implements the displayed
map on the scaled model's right disk. Its fourth power implements the
right generator there, and conjugating by negation implements the left
generator on the scaled left disk.
[Fixed permutations for folded words](../../TDCSG/CriticalRadius/FoldedChordCopy.lean)

The two words are valid at folded radius $s=0.81178713$. A change
of magnitude at most $r/2-s$ in the start preserves their validity at
physical radius $r$ because each switch is an isometry. For model radius
$R$, the disk centred at $c$ of radius $R|c|$ lies inside the allowed
perturbation region if
$$
(1+R)|c|\le r/2-s.
$$
The same norm bound holds on the disk about $-c$. Lean proves
$0<|P-Q|\le 0.000000665$ and $|\zeta-\zeta^6|\ge 1.5636$.
The two applications for the chord use the rational inequalities
$$
\begin{aligned}
(1+29)\frac{0.000000665}{1.5636}
&\le \frac{1.62361}{2}-0.81178713
=0.00001787,\\
(1+1.62361)\frac{0.000000665}{1.5636}
&\le \frac{1.623576492}{2}-0.81178713
=0.000001116 .
\end{aligned}
$$
[Endpoint gap](../../TDCSG/CriticalRadius/SevenClosePair.lean) ·
[Rotation separation](../../TDCSG/CriticalRadius/SevenLocalCopy.lean) ·
[Two radius inequalities](../../TDCSG/CriticalRadius/SevenChordCopy.lean)

## Transferring a chord with finitely many return words

The scaling in physical coordinates is $z\mapsto 2cz$. For each model
generator, the proof uses its implementing permutation on the
corresponding model disk and the identity when the model generator
fixes points outside that disk. These two choices give a finite set of
target permutations whose values cover the model generator at every
point. Finite sets of choices can be composed or inverted to simulate
any fixed model word. Each resulting permutation has a representative
rotation word at the target radius. Thus the finite model list of
return words becomes a finite target list, allowing the choice of word
to vary with the chord point.

Under the scaling, a chord with seed $P_0$ and direction $U$ has seed
$2cP_0$ and direction $2cU$. These are algebraic and the direction is
nonzero. All parameters reachable using the model's return words are
reachable on the scaled chord using the target list. Starting with the
order-seven chord at radius $29$, the two applications preserve
infinitely many reachable parameters. The resulting chord gives a
parallel slice walk at $1.623576492$ and at every larger radius.
[Finite word simulation](../../TDCSG/CriticalRadius/ChordCopy.lean) ·
[Model chord and slice criterion](../../TDCSG/CriticalRadius/SliceOrders.lean) ·
[Order-seven chord construction](../../TDCSG/CriticalRadius/SevenChordCopy.lean)

## Transferring a finite dense coset cover

The radius-$13$ model has an infinite switch walk in two distinct
cosets of a dense subgroup with a proper integer height. Pass to its
infinite restricted orbit, including the intermediate turns. A fixed
target word for each scaled generator simulates every active model
turn. All intermediate points remain in a finite union of rotated
and translated images of the scaled restriction set, which preserves
a finite cover by dense proper-height cosets. The restricted-orbit
equivalence then gives a dense coset walk at the target radius.

The first displayed margin still holds with $R=13$ in place of $29$.
The second margin is the same, with $R=1.62361$, and gives a finite
cover at $1.623576492$. The monotonicity of the witness gives one
at the original candidate radius as well.
[Scaled-copy theorem](../../TDCSG/CriticalRadius/DenseCosetCopy.lean) ·
[Lean order-seven transfers](../../TDCSG/CriticalRadius/SevenChordCopy.lean)

## The orbit copy from the original candidate

The same close pair also gives the separately checked bound
$r_c(7)\le 1.6235766$. That argument uses the infinite orbit supplied
by the four-word construction at `Seven.candidate` as its model. With
$R=\texttt{Seven.candidate}<1.63$ and the weaker separation bound
$|\zeta-\zeta^6|\ge1.55$, the margin follows from
$$
(1+1.63)\frac{0.000000665}{1.55}
< \frac{1.6235766}{2}-0.81178713=0.00000117.
$$
The two implemented turns preserve a union of orbits of the scaled
seed and its negation, conjugate and negated conjugate along the
embedded model orbit. This union is infinite, which forces an infinite
physical group.
[Model infinite orbit](seven-upper.md) ·
[General orbit copy](../../TDCSG/CriticalRadius/LocalCopy.lean) ·
[Lean bound at $1.6235766$](../../TDCSG/CriticalRadius/SevenClosePair.lean)

## How the kernel checks the words

The certificate stores folded positions on a dyadic grid of scale $2^{62}$.
An integer coordinate $a$ represents $a/2^{62}-2$, so the updates use
natural-number arithmetic. The checker compares squared radii by integer
arithmetic, checks that each coordinate subtraction is defined without
truncation, and requires the final grid point of each block to match the
start of the next. It checks the start, every intermediate grid point
and the end of each word against the closed disk of radius $0.81178712$.
Every block is checked by `decide +kernel`.
[Grid and block checker](../../TDCSG/CriticalRadius/SevenClosePair.lean)

There are seven valid switch digits, $0$ through $6$, stored in three bits
each. A `.block size (pack [...])` combines its hexadecimal limbs as a
single integer, with limb $j$ shifted left by $256j$ bits starting at $j=0$.
Starting with the least significant bits, read the integer modulo $8$ and
then divide it by $8$. Repeat for exactly `size` digits, including any zeros
in the high bits, and require the remaining integer to be zero. The
chronological word of an `.append` is its left word followed by its right
word. Each full block has $512$ digits.
[Packed certificates](../../TDCSG/CriticalRadius/SevenClosePair.lean)

The grid proof encloses the first root of unity using the real cyclotomic
cubic and the positive imaginary part of the unit complex number. A power
estimate and rational calculations give a norm error at most
$\varepsilon=2.5\cdot10^{-18}$ for every grid root and each half-root start.
Each exact switch subtracts the input from the corresponding root, so it
increases the bound on the norm error by at most $\varepsilon$.
Through $60{,}000$ switches the error is at most $60{,}001\varepsilon$.
The checked grid radius plus this error is below $0.81178713$.

The final grid coordinates have the same imaginary component. Exact
arithmetic bounds their distance between $0.000000663$ and $0.000000664$.
Including the endpoint errors $58{,}471\varepsilon$ and
$59{,}473\varepsilon$ proves the stated positive gap for the exact
endpoints. All disk and gap bounds in the certificate are rational
inequalities checked in Lean.
[Root bounds, error propagation and endpoint check](../../TDCSG/CriticalRadius/SevenClosePair.lean)

## Consequences at the candidate radius

Since the candidate is strictly above $r_c(7)$, there is an infinite
injective normalized switch walk there whose centres lie in finitely
many translates of a subgroup with a proper integer height. Properness
means that any simultaneous bound on the norm and on the absolute
height allows only finitely many subgroup elements. There is also a
single coset bound for all prefix lengths in the bounded-coset threshold
criterion. Signed switch balance fails at the candidate, and some positive
tolerance admits no bounded folded potential for the unit weight.

The conditional coset obstructions that assume equality with the candidate
are vacuous. The contact obstruction at the candidate still holds, and
the two-window descent assumptions cannot all hold there because they
would imply equality.
[Lean consequences](../../TDCSG/CriticalRadius/SevenConsequences.lean) ·
[Candidate contacts](seven-candidate.md#boundary-contacts-at-the-candidate-radius) ·
[First-return tests](seven-induction.md)
