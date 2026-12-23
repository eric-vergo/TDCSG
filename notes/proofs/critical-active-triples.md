# One limiting triple of a critical walk

Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

Let the rotation orders $m,n\ge 3$ have least common multiple $N$
equal to five or at least seven. Use closed disks of common radius
at $-1,1$. Write $F$ for the first infinite-orbit radius and
$T_k$ for the minimum radius allowing $k+2$ distinct affine frames
at one seed. Then $T_k\uparrow F$. A frame is the full affine
isometry accumulated by a walk. A test is the inverse image of
the disk center under the current frame, before the next turn.

**One limiting support suffices.** On any injective active frame
ray at $F$, choose any sequence of windows of lengths $k+1$.
There is a subsequence with three tests per window converging to
a triple $x$ on the circle of the seed $p$. No open disk of
radius $F$ contains $x$. Repetition of a contact is allowed.
If a single isometric copy of $x$ belongs to a compact discounted
state fitting at $F$, then
$$
  F^2,\quad |x_j-x_l|^2 \in \mathbb Q(\zeta_N)\cap\mathbb R
  \qquad (0\le j,l<3).
$$
In particular $F$ is algebraic under that hypothesis.
The state may choose a separate center for every tuple. There is
no registration requirement on the other tests.

## Selecting a support

**Lean.** [ActiveTriple](../../TDCSG/CriticalRadius/ActiveTriple.lean)
uses a finite minimum disk $B(c,r)$. For every proposed center $q$
some contact $z$ satisfies
$$
  |z-q|^2\ge r^2+|c-q|^2.
$$
Otherwise every contact moves strictly inside on shifting the
center slightly toward $q$, and all the other finite tests stay
inside. Helly's theorem on the open disks about the contacts
selects at most three that still exclude any improvement.
The same inequality holds for that triple. The planar support
and displacement facts are classical. Compare
[Welzl on minimum disks](https://www.ibr.cs.tu-bs.de/courses/ws2122/ag/otherstuff/smallest-disk-welzl.pdf)
and Lemma 2.1 of [Bădoiu and Clarkson](https://ti.inf.ethz.ch/ew/courses/ApproxGeom05/paper/badoiu_clarkson_02.pdf).

The theorem `tree` takes the triple from the short optimal test
set for $T_k$. The theorem `window` works instead with any
$k+1$ consecutive tests on a ray. Rebase at the start of the
window. Any enclosing disk replays $k+2$ distinct frames,
so at budget $R$ its minimum disk satisfies
$$
  T_k\le r\le R,\qquad |c-p|^2\le R^2-r^2.
$$
At $R=F$ this forces $c\to p$ uniformly in the starting index.
Compactness and closedness of the support condition give the
claimed limit in [exists_along and Along.tight](../../TDCSG/CriticalRadius/ActiveTripleLimit.lean).
The ray itself exists by
[exists_activeFrameRay_firstRadius](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean).
The existence proof starts from the identity frame. A general ray
carries its own initial frame. The window argument rebases the
frame at its starting index to the identity. Its injectivity concerns
frames. Sites and tests may repeat.

## Fixing the shape on an extreme subset

**Lean.** Use the [discount hypotheses](critical-reduced-pair.md#the-mixed-triple-criterion)
on finitely many states over $K=\mathbb Q(\zeta_N)$. In the compact
root take all translates of the registered triple $f\circ x$.
This closed subset is extreme. In a strict convex combination,
combine the two enclosing centers. The displacement inequality
makes this the unique center of the result. All three coordinates
are on the rim, so strict convexity forces equality of the two
centered vectors at each coordinate. Both summands are translates
of the prescribed shape. This step uses the rim condition even
for the third point of a triangle with a diameter.

Take an extreme point of the subset. It is extreme in the root,
so `Discounts.mem` puts its coordinates in $K$. Subtracting the
first point removes the unknown translation. The center of the
translated minimum disk is in $K$ by the finite contact theorem.
Thus all three $f(x_j)-f(p)$ lie in $K$. Squared norms give the
claim. See [Supports.extreme, Along.vectors and Along.field](../../TDCSG/CriticalRadius/ActiveTripleField.lean).
This argument does not place the original seed in $K$.

## Reading positions from symbols

**Lean.** If an isometry $f$ takes each test of a window within
$\varepsilon$ of any test on another ray of the same orders and
budget $R$ with seed $q$, `match_bound` gives
$$
 |f(p)-q|\le 2\sqrt{(R+\varepsilon)^2-T_k^2}.
$$
Indeed, both candidate centers lie within the square-root bound
of the minimum center. For two occurrences of the same $k+1$
active disk choices the initial physical positions satisfy this
bound with $\varepsilon=0$, by transporting one starting position
back through the other's frame.
[site_bound and distinguish](../../TDCSG/CriticalRadius/ActiveTripleItinerary.lean)
therefore give a uniform finite prefix distinguishing any two
critical positions separated by a prescribed positive distance.
On these injective critical rays an infinite active itinerary
determines the physical position. One position can support several
itineraries or frames.

## How much of a gap does a return force?

**Lean.** Let $D_k$ count the distinct length-$(k+1)$ words of disk centres on
one injective active frame ray at $F$. For $N=\operatorname{lcm}(m,n)$
and $d=\varphi(N)$, the [language bound](../../TDCSG/CriticalRadius/ReturnGapComplexity.lean)
gives
$$
 (F^2-T_k^2)(N D_k)^{d-2}\ge 1.
$$
It also covers the closure of the physical sites by $D_k$ closed sets
of diameter at most $2\sqrt{F^2-T_k^2}$. Use $D_k\le 2^{k+1}$ for
a bound independent of the itinerary. At $(7,14)$ the exponent is four.
These are counts on one ray. They give no invariant measure or entropy
formula by themselves.

Indeed, among $ND_k+1$ starting positions two have the same word and
the same initial slope. Let $C$ count centre changes between the two
starts. The [return inequality](../../TDCSG/CriticalRadius/ReturnGap.lean)
replaces $ND_k$ above by $C$. More locally, if $L+1$ consecutive
starts exhibit just $P$ words with $NP\le L$, the same argument
gives a return with $C\le L$. Dividing the test displacement by two
makes each switch contribute a signed $N$th root of unity, while repeated turns
about the same centre contribute zero. The normalized displacement is
nonzero by frame injectivity. Its other conjugates have modulus at most
$C$. Its algebraic norm gives the lower bound and the shared word
gives the upper bound.

There is also a local geometric test. Suppose two matching windows start
at $s,t$ with the same slope. Write $\Delta$ for half the difference
of their first pulled-back tests. Corresponding tests in the two windows
differ by the same translation. The midpoint construction in
`support_sq_add_return_sq_le` implies that any supporting triple
in the first window has squared radius at most $F^2-|\Delta|^2$.

[Sevenfold example](../../TDCSG/CriticalRadius/ReturnGapSeven.lean).
The folded word $[0,6,5,4,3,1]$ translates by a vector of modulus
greater than $23/50$. At $(7,14)$, if a return has that normalized
modulus and the budget is at most $203/125$, every such supporting
radius is below $39/25$. Since $F_{7,14}\le F_{7,7}\le1.6235761558844$
and $F_{7,7}>1.621$,
this excludes any isometric copy of a sevenfold critical limiting
support in such a window on a mixed critical ray. See
`no_seven_limit_in_bridge_window`.

**Finite replay and written application.** The [bridge prefix](../../scripts/critical-radius/ReturnGap.lean)
on the upper witness gives the same 53 centre symbols just after
digits 5 and 11, counting from one. Write $A,B$ for elementary
clockwise turns on the left and right. The first six runs form
$W=B^{12}A^6B^{12}A^6B^{12}A^5$. The next six runs form $WA$.
Each right run doubles the seventh-turn count at order fourteen.

In fact any occurrence of $WW$ on a mixed active frame ray suffices.
The first copy turns through $70$ fourteenth-turns, so the incoming
slope repeats. In the [bridge registration](critical-reduced-pair.md#a-mixed-family-with-an-upper-certificate)
it is $\zeta_7^{-1}$ at both cuts. Each switch contributes the
inverse outgoing slope times the signed change of centre divided
by two. Thus $\Delta=-1+\zeta_7^6-\zeta_7^5+\zeta_7^4-\zeta_7^3+\zeta_7$,
exactly the folded translation. Changing the incoming slope rotates
this vector. The return has $C=6$ and $k=52$. The replay does not
establish that a mixed critical ray contains $WW$. Algebraicity
remains open. See the [independent review](referee-report-return-gap.md).

## A failed transfer at multiples of seven

**Lean.** When $m,n\ge180$ the [quadratic bound](../../TDCSG/Supercritical/QuadraticBounds.lean)
gives $F_{m,n}\le1+20000/180^2<1.621<F_{7,7}$.
Consequently no state registering unbounded sevenfold frames can
fit at $F_{m,n}$. Even one sevenfold critical limiting support is
too large. See [no_fit_of_seven and no_seven_limit](../../TDCSG/CriticalRadius/ActiveTripleSeven.lean).
This includes $(182,189)$.

**Application and gap.** The [two reduced substitutions](critical-reduced-pair.md#a-mixed-family-with-an-upper-certificate)
supply sevenfold registration by a written argument. Keeping the
whole model at large multiples of seven therefore fails even
though the walks remain legal upper witnesses. At $(7,14)$ and
$(7,7)$ no matching discounted state at $F$ is established here.
A next test is to compare the three squared chord lengths of
surviving window supports with the possible extreme shapes of
the shorter substitution. A mismatch excludes that match. A
positive result still needs a fit of the chosen state at $F$.

## Reproduction

Run `lake build TDCSG.CriticalRadius.ReturnGapSeven TDCSG.CriticalRadius.ActiveTripleSeven` and
`lake env lean --run scripts/critical-radius/ReturnGap.lean` for the return bounds.
The numerical moduli in the output are illustrative. The lower bound
$23/50$ is proved using exact inequalities.

Build `TDCSG.CriticalRadius.ActiveTripleSeven` and
`TDCSG.CriticalRadius.ActiveTripleItinerary` with `lake build`.
Run [the downstream checks](../../scripts/critical-radius/ActiveTriple.lean) with
`lake env lean scripts/critical-radius/ActiveTriple.lean`. They cover disjoint
windows at $(7,14)$, the conditional field conclusion, a forbidden
transfer, seed recovery and equality in the displacement estimate
for padded antipodes. The axiom checks use only propositional
extensionality, classical choice and the quotient axiom.
