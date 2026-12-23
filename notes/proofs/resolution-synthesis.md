# What a tie near the first possible weight reveals

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Two different principal character rows can give the same reading. **As
the weight approaches the infimum of these ties, the rows must
eventually disagree at each fixed prime.** Applied at the least common
multiples of disk orders, this gives a sharp restriction on two
experiments with opposite golden contact tests. If they have the same
number of signed turn residues, that number must be one for ties to
approach the infimum.
Even requiring equal field degrees and many further ties leaves this case
possible.

The weight belongs to a generating series. The disk radius enters a
separate test of where a rotation word can act. Three comparisons
explain why the distinction matters. Which arithmetic information
survives a reading? How much motion does a common word require? Which
hidden labels can a receiver recover?

## A finite test for approaching the first tie

For positive integers $n$ and weights $0<x<1$ put
$$
P_n(x)=\sum_{i\ge1,\ \gcd(i,n)=1}x^i,\qquad
F(x)=\sum_{j\ge0}x^{2^j},\qquad D(x)=\frac{x}{1-x^2}-F(x).
$$
The numerator $(1-x^n)P_n(x)$ is the principal Fekete polynomial of
[Chidambaram, Mináč, Nguyen and Tân](https://arxiv.org/abs/2307.14896).
The difference of two readings is a series with coefficients in
$\{-1,0,1\}$. Compare [Shmerkin and Solomyak](https://arxiv.org/abs/math/0504545)
on double zeros of series with this alphabet. Here we seek any interior
zero, with the extra arithmetic constraint that each row is a
coprimality test.

A **tie** requires $P_n(x)=P_m(x)$ and different sets of prime divisors.
The [infimum theorem](holonomy-principal-floor.md) gives an unattained
infimum $t$, the unique zero of $D$ in $(0,1)$, with
$0.758651<t<0.758652$. For each fixed inequivalent pair the
[exceptional weights](holonomy-exceptional-reading.md) are finite in
number and algebraic irrational.

**Theorem.** Let $\mathcal P$ be any family of ordered pairs of positive
levels. There are ties from $\mathcal P$ in every $(t,t+\epsilon)$,
$\epsilon>0$, if and only if for every integer $B\ge2$ some pair in
$\mathcal P$ has the following form in one of its two orientations.

| Test through $B$ | First level $n$ | Second level $m$ |
| --- | --- | --- |
| Prime divisors | Odd, divisible by every odd prime $\le B$ | Even, divisible by no odd prime $\le B$ |
| Indices $1\le i\le B$ with coefficient one | Powers of two, including one | Odd integers |

Either row of the table suffices. The ordering in $\mathcal P$ stays
fixed. Only the comparison with the table allows exchange. For instance
the first level in $\mathcal P$ can be fixed at two, as in
[`reversed`](../../scripts/continuation/Resolution.lean). The theorem concerns a
family of pairs. It gives no upper cutoff on *all* ties of a matching pair.
[Lean definitions and equivalences](../../TDCSG/Continuation/ResolutionFamilies.lean)
are `Approaches`, `approaches_iff` and `approaches_iff_primes`.

**Necessity.** Through $19/25$ the [equal-parity exclusion](../../TDCSG/Continuation/PrincipalFloorParity.lean)
lets us put the odd level first. At a tie
$$
D(x)=\big(P_n(x)-F(x)\big)+\big(P_2(x)-P_m(x)\big).
$$
Both differences have nonnegative coefficients. Any wrong digit through
$B$ contributes at least $x^B$. Also $F(x)\ge F(t)$, so on $[t,19/25]$
$$
D(x)\le P_2(x)-P_2(t)
=\frac{1+xt}{(1-x^2)(1-t^2)}(x-t)\le 9(x-t).
$$
Thus $x-t<t^B/9$ forces every digit through $B$ when $x\le19/25$.
The estimate uses no bound on either level.
[`mismatch_cost`, `matches_of_collision`](../../TDCSG/Continuation/ResolutionBounds.lean)
and [`gap_le`, `matches_of_close`](../../TDCSG/Continuation/ResolutionFamilies.lean)
give the two steps.

**Sufficiency.** Take $t<y<\min(1,t+\epsilon)$ and choose $B\ge2$
large enough that $2y^{B+1}/(1-y)<D(y)$. Matching prefixes leave at
most these two geometric tails in the displayed sum of deviations.
Hence $P_n(y)<P_m(y)$. At $t$ the reverse inequality is strict, since
the odd level retains all powers of two and a prime larger than both
$n$ and two. Continuity yields a genuine tie strictly between $t$ and
$y$. The same $B$ works for every matching pair by
[`Matches.crossing`](../../TDCSG/Continuation/ResolutionBounds.lean)
and `crossing_cutoff`.

Write $\varphi(n)$ for Euler’s totient, the degree of the rotation field
at level $n$. In every family satisfying the theorem, pairs with
$\max(\varphi(n),\varphi(m))$ above any fixed bound still give ties
arbitrarily close above $t$, by
[`Approaches.unbounded`](../../TDCSG/Continuation/Resolution.lean).
A prime $p$ forced into one level forces $p-1$ to divide its degree.
Among ties below $0.758652$ the [sharp minima](continuation-price-floor.md)
are $307\,444\,891\,294\,245\,705$ for the larger level and
$85\,287\,729\,364\,992\,000$
for the larger degree. The product of the odd primes through 47 paired
with two attains both. A [finer bracket](../../scripts/reviews/ResolutionReview.lean)
is $0.7586512733<t<0.7586512734$.

**Replacement principle.** For any tie $x\le19/25$, put the odd level
$n$ first and the even level $m$ second. Let $L$ be the product of
the first $s$ odd primes, where $s$ is the number of distinct primes
dividing $n$. Then $(L,2)$ has a tie in $(t,x]$, strictly before $x$
if the odd support changed. Indeed, in that case the smallest prime
in exactly one odd support divides $L$. The first differing coefficient
orders these two rows throughout this interval. Thus
$P_L(x)\le P_n(x)=P_m(x)\le P_2(x)$, with strict first inequality
for changed support. At $t$ we have $P_L(t)>P_2(t)$. See
[`initial_primes` and `replacement`](../../scripts/reviews/ResolutionReview.lean),
which allow any initial segment of at least $s$ odd primes.
A further question is how fast the least possible level grows as the
allowed gap above $t$ shrinks.

![The odd prime product and level two through index 53, with the necessary and sufficient cost estimates](../figures/physics/principal-prime-price.svg)

## Which disk data survive?

Use the [two-disk action](https://arxiv.org/abs/2302.12950) with
centres $-1,1$. For orders $s,u>1$ choose the reading level
$n=\operatorname{lcm}(s,u)$ externally. Fix one signed word and
consider all spellings of its unrestricted affine map. The
[number of left turn residues](critical-spelling-reduction.md)
modulo $s$ is $\gcd(s,u)/\Phi_n(1)$, where $\Phi_n$ is the cyclotomic
polynomial. This count imposes no common radius of activity.

The [golden two-contact test](../../TDCSG/Continuation/OpeningSynthesis.lean)
uses the mechanical sequence of slope $\alpha=(\sqrt5-1)/2$. It asks
for two words with zero signed totals and an attained placement minimum
above a specified bound, independent of phase. At phase $1-\alpha$
exactly the first two selected words require the rim. For orders greater
than one, the test holds at every bound exactly when five divides the
level.

The two size minima above persist even for admissible disk systems.
Put $L=307444891294245705$. The systems $(L,5)$ and $(8,8)$ have
levels $L$ and eight. Level eight retains exactly the odd indices.
[`sharp_admissible`](../../scripts/reviews/ResolutionReview.lean) gives a
tie below $0.758652$, opposite golden tests at every bound and
residue counts five and four for every signed word.

**Disk theorem.** Fix a positive rational degree ratio $Y/X$ (first
over second), nonnegative integers $d,e,k$ and a weight $t<a<1$. Take
two order pairs with counts $d,e$ respectively, all orders greater
than one. Require the golden test at the first level and its failure
at the second for every bound. Require $k$
distinct further equalities of readings in $(a,1)$ for the same two
levels. Ties can approach $t$ from above under all these conditions
exactly when
$$
d\text{ is odd},\qquad e=2^j\quad(j\ge0).
$$
See [`DiskPair`, `disk_iff` and `common_iff`](../../TDCSG/Continuation/Resolution.lean).
The two degrees and the weights are chosen with the orders. Taking the
early tie below $a$ gives at least $k+1$ distinct exceptional weights.

* **One early tie already suffices for the obstruction.** Set
  $B=\max(5,e)$. Under the distance bound above, five fixes the
  orientation. Since $d\mid n$ and $e\mid m$, the first count is odd.
  Every odd prime divisor of $e$ would be at most $B$ and coprime to
  $m$. Zero counts cannot divide a positive level.
* **Construction.** For arbitrarily large $B\ge5$ start with
  $d\prod_{3\le p\le B,\ p\ \mathrm{prime}}p$ and $2e$.
  [Degree refinement](holonomy-degree-balance.md) preserves both
  prefixes and these base divisors while imposing the degree ratio and
  further ties. A divisor with cofactor greater than one is realizable
  as a count by `realize_of_cofactor`. At a prime-power level $p^h$
  the cofactor supplies the factor $p$ lost to $\Phi_{p^h}(1)$.
  This is why $2e$ suffices even if the second level stays a power of two.

[Downstream checks](../../scripts/continuation/Resolution.lean) use $(d,e)=(15,4)$
at degree ratio $3/2$, exclude $(1,3)$ even at $k=0$, and realize
$(1,1)$ with equal degrees above any prescribed bound. Without the
early tie, [the criterion](separation-synthesis.md) only requires
positive counts and $5\nmid e$. At a rational weight the reading
instead fixes prime support. At weight $1/2$, the
[norm bound](holonomy-reading-norm.md) for a nonzero difference uses
the degree of that difference. For principal rows the degree is one
and the lower bound is $1/\operatorname{lcm}(2^n-1,2^m-1)$, even
when the rotation fields have large degrees.

## Arithmetic dimension and the information in a record

The word problem uses the **field** as well as its degree. For admissible
orders, both at least three and with least common multiple five or at
least seven, take a rotation field of degree four. For every irrational
slope in this field between zero and one, the [infimum over two selected
return words](critical-quartic-tracks.md) is the first infinite-orbit
radius. Above it a pair can work for all phases. For the mixed
word model, attainment is equivalent to uniform control of the
conjugates of prefix offsets along arbitrarily close competitors. At
seven, rank at least five for the short shifts at every scale at one
critical seed would suffice for the infimum result.
This hypothesis remains open. Orders five and twelve have the same
[single-probe endpoint exponent](physics-finite-freedom.md) of two,
yet only the first field
[contains the golden slope](../../TDCSG/CriticalRadius/SturmianSlope.lean).
The principal weight $t$ has no role in measuring these radii.

At order 49, subtract the cyclic-table contraction from the product-table
contraction at the same positive replica count and rational weights
$(a,b,c)$ of sum zero. Every [graph contraction gap](physics-single-repeat.md)
through seventeen entries is a known multiple of
$K=(abc)^5(a^2+b^2+c^2)$. One column repetition reads $4116K$.
If $abc\ne0$, distinct unordered triples with equal $K$ would require
eighteen entries to distinguish. The remaining existence test at
$K=-192$ asks for a second nonzero rational $x=1/(abc)$ such that
$T^3-(K/2)x^5T-1/x$ splits over the rationals. The known triple
$(1,1,-2)$ gives $x=-1/2$. For a zero product the conclusion changes.
The [missing-colour test](referee-report-modes.md) gives $(1,0,-1)$
and $(2,0,-2)$ with equal gaps at every degree. For nonzero products
the test for rational rescaling of primitive directions uses prime
exponents modulo seventeen, as in
[`scaled_collision_iff_factorization_modEq`](../../TDCSG/Physics/SingleRepeatArithmetic.lean).

## What one word can cover

For the fivefold closed action write $R=\sqrt{3+\phi}$, with
$\phi=(1+\sqrt5)/2$, $O_r(x)$ for the orbit and $T(x)$ for its
first infinite radius. At and above any fixed cutoff greater than $R$, a
[single finite family of word tests](../../TDCSG/Walls/CutDescentLimits.lean)
detects closed and strict infinitude by changing $\le$ to $<$.
The family may grow as the cutoff decreases. The
[endpoint price](walls-cut-descent.md) on represented pairs is the
supremum of finite barrier bounds from either endpoint. At $R$ a
word can attain a price for which no finite barrier is sharp.
At the [tenfold overlap threshold](walls-cut-descent-ten.md) one
specific pair needs all 52 sites from one end and allows no finite
barrier from the other. Uniform sufficiency of 52 remains open.

Let $A$ be the [Penrose transport anchors](walls-penrose-transport.md)
for $x$ at $r$. One anchor must work for both prescribed tilings, for
each bounded crop at all sufficiently deep deflations. Include tiles
crossing the crop boundary and one fully active word per side direction
on the entire lens of possible starts. In crop coordinates, for crop
radius $L$ and directed side $d$, this means all $p$ with
$|p|,|p+d|\le L+4$. Then
$A=O_r(x)\cap\{T<r\}$. Combining this with the strict component of an
infinite closed orbit gives [`anchor_limits`](../../scripts/continuation/Resolution.lean).
For $r>R$ and $O_r(x)$ infinite,
$$
O_r(x)\setminus A\text{ is finite},\qquad
A'=O_r(x)'=\{T\le r\}'=\overline{\{T<r\}}.
$$
Primes here mean accumulation points. The initial path can require a
rim contact when $r=T(x)>R$. At $R$ even the infinite orbit of zero
has no such anchor.

Let $\zeta=\exp(2\pi i/5)$ and $h_k=2(\zeta-\zeta^2)(\phi-1)^k$.
For **all** shifts in $h_k\mathbb Z[\zeta]$ at any scale $k$, the
[minimum activation radius](walls-midpoint-lens.md) for a physical
disk of radius $\rho>0$ centred at $c$ is $T(c)+\rho$, including
$T(c)=R$. Each displacement gets one word valid wherever both endpoints
fit. The same word works for unused pairs of the same displacement,
so this test alone cannot select the edges. A useful next comparison
is the cost of one word restricted to actual edges against that on the
full lens. For just the ten side directions the
[fixed-disk test](referee-report-lenses.md) gives the same cutoff for feasibility at all sufficiently deep scales.

![Ten fivefold displacement lenses. A 3–4–5 triangle shows the margin for the illustrated displacement.](../figures/physics/fivefold-lens-price.svg)

## Which hidden labels can be reconstructed?

A word can depend on a
[target assignment](registered-synthesis.md#how-many-targets-can-one-word-serve)
while moving all its probes together. For a quarter-turn and a half-turn
at radius two, requiring one word to swap ticks 2 and 3 at two opposite
[registrations](physics-shared-clock.md) raises the planar cost from
seven to ten signed blocks. A block is an arbitrary signed power of
one generator. Asking for spin adds a choice above each permutation.

* On [six registered sites](smoothing-square-extension.md) of two
  adjacent squares, each of 120 permutations has 1,024 phase lifts.
  A lift records the permutation and the phase on each input site.
  The chronological exchange `BABAA` has order two on sites. Its lifts have order
  four or eight, with counts 256 and 768. This rules out choosing one
  lift per permutation compatibly with composition. After squaring
  phases, [the colour offsets](../../scripts/smoothing/SquareExtension.lean)
  give such a choice. A test beyond this example is to start with
  cycles joined one site at a time and check which obstructions
  appear when an extra joint closes a loop.
* On [seven sites](physics-lift-span.md) of two order-four cycles
  sharing one site at radius two, the target $(0\,5\,6)$ has 64 even
  relative sign masks. Each mask lists inputs with spin negated relative
  to a reference path. Full-turn edits on one shortest route reach 32
  masks. Two routes reach 48, and three cover all 64 at seven signed
  blocks. Counting individual signed quarter-turns gives minimum eight
  and just three masks at that length. The [independent search](referee-report-spin-words.md)
  finds the other 61 first appearing in groups of 22, 32 and seven at
  lengths ten, twelve and fourteen. The count of 61 is a Lean theorem.
  The breakdown by length is computational.
  [`cost_units`](../../scripts/continuation/Resolution.lean) separates the two tests
  by the mask $\{0,1\}$. It remains open whether the least number
  of shortest routes needed for all signs can grow without bound.
* For a repeated [smooth twist](smoothing-tuple-torus.md), a simultaneous
  phase target lies in the forward closure exactly when it respects
  every integer relation of the turn vector modulo one. The vector
  $(\sqrt2,2\sqrt2)$ misses $(0,1/2)$ despite density in each coordinate.
  With two centres $0,1$ and continuous profiles injective on positive
  radii, choose seeds away from one centre. If their turns there
  together with one are rationally independent, common forward words
  give a dense set of tuples. The
  [logistic example](../../scripts/smoothing/TupleTorus.lean) realizes turns $\sqrt2/8,\sqrt3/8$. Density supplies no length bound. Even
  initially resonant vectors at both centres can give density after a
  [change of tuple in the closure](referee-report-crossings.md).
  That example uses linear profiles. A test for bounded sigmoids is
  to realize the two initial relations and prove subsequent density.

## What a missing route costs

In the [reflected 27-row experiment](physics-marker-rate.md), encode
ten logical dimensions by a complex isometry. Each of two routes
appends a pure marker to the packed output. Let $p_*$ be the smaller
route probability, $h$ the absolute marker inner product and
$q=p_*h^2$. Testing the more probable marker's ray gives guess error
$q$. For the original encoder and conditional correction this costs
$9q/50$ in entanglement infidelity on the maximally mixed input.

Write $E$ for the infimum of that infidelity over all such isometries
and all complete finite decoders acting jointly on the received registers.
For $q>0$, [`strict_rate`](../../scripts/continuation/Resolution.lean) and
[`loss_lt`](../../TDCSG/Physics/MarkerTilt.lean) give
$$
\frac{q}{14400}\le E<L(q)
=\frac9{50}\left(1-\sqrt{\frac{1+(1-2q)^2}{2}}\right)<\frac9{50}q.
$$
The [signed rank bound](../../TDCSG/Physics/MarkerRateLower.lean)
applies to every joint decoder. The [one-mode optimum](physics-marker-tilt.md)
$L(q)$ holds with the test and decoder fixed, adjusting the
antisymmetric combination of the last two logical columns. Adjusting
the symmetric combination as well gives a strictly better isometry
for that very decoder since $0<q\le1/2$. If $q=0$, the original
construction already achieves zero. The optimal coefficient over
arbitrary encoders remains open. A concrete test is to optimize both
amplitude pairs in [`MarkerTilt.rating`](../../TDCSG/Physics/MarkerTilt.lean)
and compare the resulting error with the best joint decoder on the
fixed original encoder.

With route probabilities $9/25,16/25$ and marker inner product
$-3i/5$, the [independent check](../../scripts/reviews/ModesReview.lean) gives
an attainable error in $[9/10^6,L(81/625))$.

In the spin problem we choose a route for each requested mask. In the
memory problem a single encoder and decoder must handle both routes.
For principal ties the construction chooses the weights together
with the competing levels. Holding a rational weight fixed removes
that ambiguity entirely at the level of prime support.

## Verification and reproduction

The [independent integrated review](referee-report-resolution-synthesis.md)
includes the full replay commands and the scope of each comparison.

The [library list](resolution-synthesis-roots.txt) gives 351 named
theorems available through `import TDCSG`. The [script list](resolution-synthesis-scripts.txt)
gives 151 more, grouped by module. Lean’s default kernel accepted
the exports with the proofs of these declarations. The only axioms
found were `propext`, `Classical.choice` and `Quot.sound`.
The finite searches printed by `#eval` and the drawings are separate
checks. Neither provides a proof of a general claim.

The independent checks cover [prime replacement and orders](referee-report-resolution.md),
[Penrose lenses](referee-report-lenses.md), [crossings, quartic orders
and smooth tuples](referee-report-crossings.md), [graph gaps and
quantum recovery](referee-report-modes.md) and [spin costs](referee-report-spin-words.md).
To check the combined examples, finite searches and figure generation
from the repository root, run

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG
lake test
lake env lean scripts/continuation/Resolution.lean
lake env lean scripts/reviews/ResolutionReview.lean
lake env lean scripts/physics/LiftSpan.lean
lake env lean scripts/reviews/SpinWordsReview.lean
lake env lean --run scripts/smoothing/SquareExtension.lean
lake env lean --run scripts/plates/ResolutionPlate.lean --check
```
