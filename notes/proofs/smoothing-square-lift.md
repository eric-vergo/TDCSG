# Six sites return and two phases change

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Two smooth disk twists of nominal order three can act exactly like
order-four twists on the same six points. Even a coherent measurement
of the half-angle spin after **every** letter agrees. Yet positions
alone miss a ten-step return which changes the relative sign of two
sites. Transport that return to any ordered pair and it supplies the
phase tests in the five-register obstruction.

![Four finite configurations and the paths of the two marked square sites](../figures/physics/15-square-lift.svg)

**Proof scope.** Lean proves the [finite orbits](smoothing-fourier-orbit.md),
the [signed word calculations](../../TDCSG/Smoothing/SquareLiftWords.lean)
and the [transfer to physical motion and error tests](../../TDCSG/Smoothing/SquareLift.lean).
It also proves that the three-site system has a spin phase of infinite
order. The [six-site count](smoothing-square-extension.md) is proved
in Lean. The other finite group sizes have written proofs. Independent
finite calculations check the counts. The shortest lengths are
[exact search results](../../scripts/smoothing/SquareLift.lean). The capacity
interpretation and the response to changing radius are written arguments.
[Independent review](referee-report-square-lift.md)

## 1. Which angle is lifted?

Use centers $0,1$ at separation one. At physical separation $d$, divide
all lengths by $d$ and the squared-radius width by $d^2$. For squared
distance $D$ from the chosen center $p$, put
$$
t=(R^2-D)/h,\qquad x(t)=\frac{e^t-1}{e^t+1},\qquad
Q(t)=\tfrac12+\tfrac32x(t)-x(t)^3,\qquad q=\pm Q(t)/n.
$$
On a position and a complex amplitude the step is
$$
(z,u)\longmapsto \big(p+e^{2\pi i q}(z-p),\, e^{\pi i q}u\big).
$$
Take the continuous signed angle before reducing it modulo a turn.
This prescription applies at the center as well. It describes a single
spin line, with the amplitude compared to a reference. A common phase
is invisible on an uncontrolled spatial register.

Let $c=\log(1+2\sqrt3/3)$ and let $b$ be the unique positive log odds
with $Q(b)=3/4$. Then $Q(c)=1$ and $Q(-c)=0$. In the first three rows
take $n=3$ and $t_*=c$. For squares take $(n,t_*)=(3,b)$ or $(4,c)$.
If $D_*$ is the moving squared radius and $F$ the squared radius of
zero turn, both conditions hold at
$$
h=\frac{F-D_*}{c+t_*},\qquad R^2=D_*+h t_* .
$$

| Sites | $D_*$ | $F$ | Positive cycles in chart order | Permutations | Diagonal returns | Lifts |
|---|---:|---:|---|---:|---:|---:|
| 3 | 1 | 3 | $(123)$ and identity | 3 | Infinite | Infinite |
| 4 | 1 | 4 | $(123),(243)$ | 12 | 432 | 5184 |
| 5 | $1/4$ | $7/4$ | $(123),(154)$ | 60 | 32 | 1920 |
| 6 | $1/2$ | $5/2$ | $(1234),(2156)$ | 120 | 1024 | 122880 |

Site labels here start at one. Lean uses zero-based indices. The first
row has a third squared distance $D=0$ at site one, the right center.
The right twist fixes all three sites. At the center
$$
x(2c)=(6\sqrt3-2)/13,\qquad Q(2c)=(2495+1602\sqrt3)/4394.
$$
The spin angle in revolutions is $Q(2c)/6$, irrational. Repeated
positive right steps give infinitely many phases while all positions
stay fixed. This is `center_infinite`. Omitting the spin at a center
would change this conclusion. At every fixed site in the remaining
rows $Q=0$. On the three-site chart this isolated phase gives a
[finite correction test](physics-triangle-memory.md) for registers
subject to a common positive word.

## 2. A short diagonal return

For the adjacent squares, label the common edge from bottom to top
$1,2$, the left edge from top to bottom $3,4$ and the right edge from
bottom to top $5,6$. Write $A,B$ for the positive left and right twists.
**Read lists in execution order.** A minus reverses the indicated twist.
Each moved site picks up one signed unit in eighths of a turn. The word
$$
 A,\ A,\ B,\ A,\ B^{-1},\ A^{-1},\ B^{-1},\ B^{-1},\ A^{-1},\ B
$$
has the following two paths. A repeated label contributes zero.

| Input | Successive sites, including the input | Signed units |
|---|---|---:|
| 1 | 1 2 3 3 4 4 3 3 3 2 1 | $+2$ |
| 5 | 5 5 5 6 6 5 5 1 2 1 5 | $-2$ |

All six paths close. In chart order the phases are $(i,1,1,1,-i,1)$.
The direct check `loopWord_spec` uses just six inputs. The two signs
are opposites, so an equal superposition on sites one and five returns
to an orthogonal state, up to an overall phase.

Here is how to move the experiment to any ordered pair. In ordinary
right-to-left composition put
$$
T=AB=(1\,5\,6\,3\,4),\qquad
H=A^2BA^{-2}=(4\,3\,5\,6).
$$
A power of $T$ followed by $A$ can bring any site other than two to
two. Then a power of $T$ moves the second site to one while fixing two.
A power of $H$ moves the third to three while fixing both. Normalizing
the target triple and undoing its word proves `three_transitive`.
For just two sites, stop at $(2,1)$ and apply $B$ to get $(1,5)$.
Execute the loop and retrace the approach. The approach phases cancel
site by site, proving `pair_loop`.

To use only the permitted forward twists, replace each unavailable
orientation by seven repetitions of its opposite. An active site makes
two full revolutions in eight steps and the spin returns. An inactive
site contributes exactly one as a phase factor. The theorem
`action_eq_table` gives both directions of this correspondence for one
common word on the actual six complex points. The length of this
substitution can exceed the minimum in §5. The theorem proves equality of
the full sets of lifted transformations across the two orders and all
four orientation choices. With signs matched, `run_eq` also gives
letter-by-letter equality at the two orders.

## 3. What is forgotten with the phases?

A lift acts on basis labels by $|j\rangle\mapsto\phi_j|\pi j\rangle$.
Forgetting $\phi$ gives the planar permutation. The kernel consists of
the transformations with $\pi=1$. In each finite case all fibers have
the same size, since composing by one lift gives a bijection from the
kernel to its fiber.

**Six sites.** The permutation group has at least $6\cdot5\cdot4=120$
elements by the triple construction. Identify the six labels with
$1,2,4,3,0,\infty$ on the projective line over the field of five
elements. The generators become $2x$ and $2-2/x$. An invertible
two-by-two matrix acts by a fractional linear transformation, unchanged
under common nonzero scaling. Counting independent columns gives the
upper bound $(25-1)(25-5)/4=120$. Every ordered triple thus has a
unique planar transporter.

The two squares are bipartite, so a returning path has an even number
of moves. Each generator is odd and contributes four modulo eight to
the sum of all input exponents. A diagonal return therefore gives
fourth roots whose product is one. Conversely pair returns supply any
fourth roots on five chosen sites, using the sixth to compensate.
The kernel is precisely this $4^5$-element group. Only $1,-1$ occur
as scalar phases. In Lean, [the two congruences](../../TDCSG/Smoothing/SquareExtensionBasic.lean)
characterize all rows over any reached permutation. The [count](../../TDCSG/Smoothing/SquareExtensionAction.lean)
gives 122,880 rows. The [replay](../../scripts/smoothing/SquareExtension.lean)
also transfers the count per permutation to the smooth phases.

**Four sites.** Both cycles are even. Transitivity and a three-cycle
fixing one point give order at least twelve, hence the whole alternating
group. Measure phases in sixths of a turn. The sum of the exponents is
zero modulo three, since each step moves three sites. Cubing an active
generator and conjugating gives a sign flip on every three-set.
Subtracting two such patterns gives any pair of flips. Together with
one odd pattern this yields all signs. In chronological order $(A,B)$
repeated three times gives a diagonal return with exponents
$(4,0,4,4)$. Subtract its conjugates to get all differences of unit
vectors modulo three. These span the zero-sum vectors. Combining the
modulo-three values with arbitrary signs gives exactly
$3^3\cdot2^4=432$ returns.

**Five sites.** Conjugating $(154)$ by powers of $(123)$ gives the
cycles $(j54)$ for $j=1,2,3$. In the stabilizer of one, $(254)$ and
$(354)$ generate the alternating group on the remaining four sites
by the preceding transitivity and stabilizer argument. The order is
therefore $5\cdot12=60$. In sixth-turn units, color the five sites
$(0,1,2,2,1)$ modulo three. Each moving edge increments the color by
its signed exponent. Thus every diagonal return consists of signs.
Generator cubes and conjugation give all three-set flips and hence
all $2^5$ signs. In particular the larger alphabet has **fewer**
diagonal returns than the four-site system.

## 4. What an error test sees

Let one unknown word act on each of several distinguishable registers.
For three copies the phase of a basis string is the product of its
three site phases. It remembers the multiplicities but forgets the
order. If all diagonal pairs agree on two strings, the six occupancy
differences are constant modulo four. Their sum is zero, so the
constant is even. The value two requires absolute differences totaling
at least twelve, impossible with three letters in each string. Zero
modulo four forces equal counts.
[Lean separation](../../TDCSG/Walls/MatchingCodeSeparation.lean)

Order itself can carry a three-dimensional quantum state. Fix $x\ne y$
and superpose the three placements of $y$ among two copies of $x$.
Every output has common phase $\phi_x^2\phi_y$. The two output names
can be separated coherently from the position of the outlier and then
discarded. The collision test is `outlier_eq_iff` in
[MatchingCode](../../TDCSG/Walls/MatchingCode.lean). To see the upper
bound, isolate a nonzero occupancy component by multiplying the
separating diagonal differences. Its compression to a correcting code
is a nonzero scalar times the identity. A repeated-letter sector has
dimension at most three. On a distinct triple a name swap acts, up to
a common phase, by three disjoint swaps. Its two eigenspaces each
have dimension three. At least one has nonzero scalar compression,
so the code dimension is at most three there as well.

For **two flagged erasures among five registers**, the same-erased-letter
part of the Knill–Laflamme equations tests the remaining three against
relative words. All words occur because the empty word is available.
The four fields of [`Rich`](../../TDCSG/Walls/MatchingCodeBridge.lean)
follow from the empty word, unit phases, triple transport and prepending
a separating pair. Prepending is important. It multiplies a phase at
the input before its label moves. `five_zero` now proves that both
purported qubit columns vanish entry by entry. It applies to the literal
forward action, without enlarging it to arbitrary monomials.

The [matching code](walls-matching-code.md) supplies the six-register
qubit and its two-site tests. It also explains why a single unflagged
independently moved register gives the same threshold. The reduction
uses the span of local words. Diagonal differences isolate any site,
and transitivity then supplies every one-site matrix unit. The
equivalence of these noise models and the operational interpretation
of the tests use the written argument in that guide. The Lean theorem
`five_zero` assumes the specified scalar equations.

## 5. How much control is needed?

Breadth-first search from the identity, retaining the whole permutation
and all input phases, gives the following first occurrences of the
30 ordered opposite pairs. The other four phases must be exactly one.

| Available letters | Minimum length and number of ordered pairs |
|---|---|
| Both orientations at each step | 10 for 26 pairs, 12 for 4 |
| One fixed orientation per center, both equal | 20 for all 30 |
| One fixed orientation per center, opposite | 14 for 14 pairs, 16 for 12, 18 for 4 |

A repeated state has the same extensions from either path. Dropping
the later copy preserves shortest lengths. The search runs both choices
in each fixed-sign row and checks the group and diagonal counts as well.
The result measures individual pair operators. A shorter family of
observations could still suffice to distinguish the occupancy sectors.

**A radius test.** At either tuned square the two observed turns are
$1/4,0$ for positive orientations. Write $a=R^2$. Their differential
at fixed input sites has rows
$$
\frac{Q'(t)}{nh}(1,-t),\qquad t=t_*,-c .
$$
Both prefactors are positive because
$Q'(t)=(3/2-3x^2)(1-x^2)/2$ and $|x|\le(\sqrt3-1)/2$ there.
The determinant is positive. Thus the observed pair locally identifies
$(a,h)$ at fixed order. The two orders can themselves be distinguished
by the derivative in $a$ at $F$. Indeed $x(\log(19/13))=3/16$ gives
$Q>3/4$ and $(19/13)^2<e^c$. Hence $b<c/2$ and
$3h_3=6/(b+c)>4/c=4h_4$. The order-three derivative is strictly smaller.
Any fixed finite set of word readings changes continuously with
$(a,h)$. This gives no uniform persistence over arbitrary word length.
A useful next test is the error in the ten-step phase difference when
the actual intermediate sites drift.

## Reproduction

    lake build TDCSG.Smoothing.SquareLift
    lake env lean scripts/smoothing/FourierOrbit.lean
    lake env lean --run scripts/smoothing/SquareLift.lean --check

The [Fourier experiment](../../scripts/smoothing/FourierOrbit.lean) uses the
two positive generators and a separate pair of words with the same
permutation. The [plate generator](../../scripts/smoothing/SquareLift.lean) checks
concrete examples through the public import and rebuilds the finite
groups from the charts. Omit `--check` to write the SVG. Only the
drawing uses floating point.
