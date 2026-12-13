# Ideas for later rounds

Authors: Eric Vergo, Claude, OpenAI GPT-6.2 Astra, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Open directions that are not part of the current work. Each entry says what the question is and what it
depends on.

## The continuation gap

Depends on: [`proofs/analytic-radius.md`](proofs/analytic-radius.md) (the result $r_A(n) = \sec(\pi/n)$),
[`proofs/regularity-scale.md`](proofs/regularity-scale.md) (thresholds of function classes) and
[`gap-structure.md`](gap-structure.md) (the group on $[r_A, r_c)$, computed).

Functions on the union of the two open disks that are invariant under each disk's rotation are forced
to be constant once $r > r_A(n)$, while the piecewise group $GG_n(r)$ stays finite up to $r_c(n)$. The
piecewise group is what the two local symmetries generate when continuation across piece boundaries is
not imposed. The interval $(r_A, r_c)$ measures that freedom.

1. **Group structure inside the gap.** [`gap-structure.md`](gap-structure.md) computes where the group
   changes in $(r_A, r_c)$ and certified lower bounds for its order. What remains: proving that the
   sampled orders are the orders, and whether the change radii accumulate only at $r_c$.
2. **Intermediate pseudogroups.** Allow continuation across some piece boundaries only (for example
   where the maps on adjacent pieces agree). This gives groups between $GG_n(r)$ and the analytic hull,
   each with its own critical radius.
3. **The ratio.** Is $(r_c - 1)/(r_A - 1)$ governed by the units of $\mathbb{Z}[\zeta_n]$, or is it
   elementary geometry?
4. **Laplace eigenfunctions.** Do invariant eigenfunctions survive at or below $r_A$? Relation to the
   Euclidean Hecke-group picture in [`analytic-continuation.md`](analytic-continuation.md).
5. **Bump thresholds and the Hausdorff picture.** In
   [§9 of the regularity scale](proofs/regularity-scale.md), is every bump-class threshold
   equal to $\max(2,d_n)$ (Conjecture 6.1)? Can $C^0$, $C^\infty$ and Gevrey rigidity differ
   below the ergodicity radius? The referee report leaves Lemma 1.3 and the full range
   of Proposition 8.2 for a further check.

## Renormalization at orders 8, 10, and 12

Depends on: [`certificates.md`](certificates.md), [`relative-certificates.md`](relative-certificates.md),
the sharp-lower-bound notes ([`proofs/sharp-lower-bound-n8.md`](proofs/sharp-lower-bound-n8.md),
[`-n12`](proofs/sharp-lower-bound-n12.md), [`-combined`](proofs/sharp-lower-bound-combined.md),
[`-limit-system`](proofs/sharp-lower-bound-limit-system.md)), the fivefold proof
[`proofs/sharp-lower-bound-n5-pentagrid.md`](proofs/sharp-lower-bound-n5-pentagrid.md) and
[`open-problem-critical-radius.md`](open-problem-critical-radius.md).

The critical radii at orders 8, 10, and 12 follow from projected barriers. The nested-window
problems below concern how the orbit structure changes near those radii.
[Barrier proof](coordinate-barriers.md)

1. **Coordinate barriers for other orders.** The fivefold proof confines integer coordinates by
   recurring levels where crossing edges have an endpoint of degree one. The proofs for orders 8,
   10, and 12 correct a projected coordinate counter with a mark on certain cap vertices. For
   larger orders, additional step sizes may require more than one integer to track the other
   projected components. Determine which orders admit a projection with only two
   incommensurable lengths, or a geometric restriction giving an effective two-length walk.
2. **Monotone growth across levels for $n = 12$.** First-return sets and core orbit classes are
   observed only to grow with the level (`sharp-lower-bound-n12.md` §8). Prove it. The natural
   argument, that the rescaled disks contain the previous ones so orbit monotonicity in $r$ applies,
   fails: the rescaled generators rotate about different centres, so the level-$m$ and
   level-$(m+1)$ systems are not one system at two radii. A proof would reduce the core statement for
   $n = 12$ to a bound on the classes of one limit relation.
3. **Diophantine control of lune points uniform in the level.** Every observed change between
   levels is preceded by a lune point (a lattice point where the circle test and its tangent-line
   test disagree). The lune lemma controls them only at bounded zoomed internal radius; a bound
   uniform in the level, or a count of lune points at growing internal radius, would control where
   changes can occur.
4. **Exact period one for $n = 12$ from a deeper level.** Exact period one is refuted from every
   starting level $m_0 \le 3$; whether it holds from some $m_0 \ge 4$ is open, and the data fit both
   answers; the smallest internal radius of a change grows with the level, so a test needs
   deeper levels on samples of larger internal radius, or an argument.
5. **Period two for $n = 8$ and $n = 10$.** The total-positivity rule predicts period two for
   both (units of norm $-1$). For $n = 5$ exact period two of first-return sets is refuted
   (`sharp-lower-bound-limit-system.md` §5), and period two survives only as monotone coarsening of
   orbit classes. $n = 8$ has only floating-point germ samples, $n = 10$ nothing; repeat the exact
   tight-point tests of `sharp-lower-bound-limit-system.md` §5 and the orbit-partition test for both.
6. **The limit of the first-return maps.** The fixed-word straight-cut limit is trivial
   (`sharp-lower-bound-limit-system.md` §3); the object to construct is the limit of the first-return
   maps to the tight cores, whose words have unbounded length, with a proof that the level-$k$
   system matches it (with the right period) from an explicit level. Conjecture S (S2) of
   `sharp-lower-bound-n8.md` is the $n = 8$ form.
7. **Self-similarity of the critical system.** For the bulk statement (S1) of
   `sharp-lower-bound-n8.md`, and its analogue for $n = 12$: compute the first-return systems on
   consecutive annuli at $r_c$, for instance from the face graph of a certified relative closure, and
   test whether their combinatorics stabilize (the method of `sharp-lower-bound-combined.md` §7,
   suggestion 3).
8. **Memory-efficient certificates.** Deep closures are large: for $n = 5$, level two needs about
   $6.9 \cdot 10^7$ maximal arcs modulo symmetry, some 39 GB in the symmetric generator, and the
   hybrid (windowed) storage saves at most about 2.5× (`relative-certificates.md` §9). Options: a
   packed arc store (fixed-width coefficients, as in `Store.lean`), disk-backed or streaming closure
   and checking, or a coarser invariant partition than the arc arrangement (for example by the set of
   available first-return germs). Finishing the check of the $n = 12$, $\delta = 1/250$ closure
   (generated, check stopped unfinished) and the window shapes for $n = 8$, $10$ that did not close
   need this.
9. **The conjugate cut-off for $n = 8, 10, 12$.** For $n = 5$ the chord part of the orbit of $0$
   reaches conjugate modulus of order $1/\delta$, and the pentagrid note
   bounds every conjugate translation by $O(1/\delta)$. The analogues for the chord of $n = 10$ and
   the self-similar chord families at $p^\ast$ for $n = 8, 12$: a lower bound of order $1/\delta$ on
   the conjugate reach, the exit index, and whether an upper bound of the same order holds.

## Fine structure of the fivefold system

Depends on: [`proofs/sharp-lower-bound-n5-pentagrid.md`](proofs/sharp-lower-bound-n5-pentagrid.md).
These questions are not
needed for any threshold; they ask how the finite groups below $\sqrt{3+\varphi}$ and the infinite
group at it are organized.

1. **The sharp constant of the conjugate reach.** The pentagrid note gives
   $M(r) \le (160\sqrt5 + 32 r_c^2)/\delta$ for the largest conjugate modulus $M(r)$ of a word-map
   translation. The orbit of $0$ alone reaches order $1/\delta$ (the archived note
   `sharp-bound-n5-conjugate.md`, Theorem 6). Determine $\liminf$ and $\limsup$ of $\delta M(r)$ as
   $r \uparrow r_c$. Data: at levels $0$–$4$ the orbit of $0$ meets $\mathbb RE$ in exactly the
   cut-and-project set $\{sE: s\in2\mathbb Z+\mathbb Z\varphi,\ sE\in D_1\cup D_2,\ |\sigma s|\le
   T_k\}$ with $\delta_kT_k\to\varphi^7/10$ (Conjecture D of the archived note
   `sharp-bound-n5-orbit-of-zero.md`); the chord exit of the orbit of $0$ at level $k$ is
   $(F_{3k+7}-1)/2$ at the first levels; and at $r_c$ the largest conjugate modulus in breadth-first
   generation $g$ of the orbit of $0$ is the chord rate $1.514\,g$. Is the chord the fastest escape
   route, for every starting point?
2. **The renormalization inclusion at $E$, and the chord-free orbits.** Conjecture RI of the archived
   note `sharp-bound-n5-critical-renormalization.md`
   ($y\sim_\delta y'\Rightarrow\Psi y\sim_{\varepsilon\delta}\Psi y'$ near $E$, $\Psi(z)=E-\varepsilon(z-E)$,
   small $\delta$) would make the orbit of $-\zeta^2$ at $r_c$ infinite (witness already computed),
   showing that infinite orbits at $r_c$ need not contain chord points: the orbits of $-\zeta^2$ and
   $(-2,-2,-1,-2)$ provably never meet the chord and exceed $3\cdot10^7$ points. The first exact
   instance suggested by its referee: RI on one chord-parallel line, in the linear model of the
   holes, with the second-order deviation controlled on lattice points by $|s||\sigma y|\ge1/4$; and
   an exact proof of RI from level 0 to level 1 by atoms. RI holds on all tested pairs within $0.76$
   of $E$ and fails at $0.775$; find the exact region (candidates: bounded by circles through $\bar E$
   and through the critical point $(-1,1,-1,-1)$ at distance $\varphi^{-1}$; the failures involve a
   40-point island).
3. **The sign flip at $E$ itself.** The first-return set of $E$ (zoomed $\eta=0$) at level $k+1$ is
   exactly the negative of that at level $k$, for $k=3,4$ (and level 5 equals levels 1 and 3), so at
   $E$ the unit $-\varepsilon$ renormalizes the returns with period one, although cuts cannot match
   (the archived note `sharp-bound-n5-period-two.md`, §6.5). Prove $R_k(0)=(-1)^{k-3}R_3(0)$ for all
   $k\ge3$ (the non-linear return defects $\tau$ with $g(E)=Q'+\varepsilon^k\tau$ satisfy
   $\tau_{k+1}=-\tau_k$), and test whether it extends to other points with an extra symmetry.
4. **Exceptional set versus growth exponent.** The orbit of $0$ at $r_c$ has box-counting dimension
   about $1.8$, close to the exponent of $|O_r(0)|$ in $1/(r_c - r)$. Test this relation on other
   orbits and for $n = 8, 12$, and ask whether the closure of the cut set at $r_c$ has measure zero.

## Formalization

Depends on: [`certificates.md`](certificates.md) §7, [`relative-certificates.md`](relative-certificates.md)
§11 and [`proofs/sharp-lower-bound-n5-pentagrid.md`](proofs/sharp-lower-bound-n5-pentagrid.md) §5.

1. **The certificate theorem in Lean.** The library has no Lean counterpart of the cut-set
   certificate: the certificate theorem is a refereed written result, and the certified ranges are
   proved modulo the computation. Formalizing it needs a Lean definition of a certificate (a finite
   arc set with conditions (C1)–(C4)) and a proof of the theorem itself, whose main cost is the cell
   decomposition of a finite arc arrangement.
2. **A verified checker.** The certificate checker as a Lean function on a certificate data type, with
   a soundness theorem from `check cert = true` to that Lean definition. This would let the kernel
   check the computed cut sets and their finiteness certificates.
3. **The relative-certificate theorem in Lean.** Theorem 4.2 of `sharp-lower-bound-combined.md`
   (with Theorem H of `relative-certificates.md` as its window-free case), and the non-norm lemma
   (Lemma 2.2 of `sharp-lower-bound-n5.md`) in the form needed for $n = 8, 10, 12$.
4. **The quantitative fivefold bounds.** The Lean proof of the fivefold threshold obtains its cut
   spacing by density and compactness. Formalize the explicit spacing $N \le 16\sqrt5/\delta$ from
   the Fibonacci return time and the conjugate bound $|\sigma(b)| \le 10N + 32$ (pentagrid note,
   Lemma 4 and §4). The natural Lean form is a Fibonacci version of the good-level recurrence
   `TDCSG.Five.exists_isGoodLevel`, with the explicit gap in place of the compactness bound; it
   gives the $O(1/\delta)$ bound on the conjugate translations.
5. **A ring structure on the model of $\mathbb Z[\zeta_5]$.** Give `TDCSG.Five.Cyc` a `CommRing`
   instance and make `embed` a ring homomorphism to $\mathbb C$, so that the `embed_*` lemmas become
   instances of `map_add`, `map_mul` and their companions. The same applies to the model
   `TDCSG.CycQ` used for $n = 8, 12$.
6. **Irrational rotations by piecewise translations.** Lean lifts an infinite
   interval walk to a disk orbit when finite chains cover the starting phases
   for each length shorter than the width. Words valid at two distinct endpoints
   can supply individual steps of the chain. The two-length irrational rotation
   and the three-word covers at orders $5$ and $10$ are verified. The remaining
   question is where restricted first returns give these chains at other orders.
   [Covered interval walks](interval-walks.md#when-a-disk-orbit-realizes-the-walk)
7. **A scoped notation for $\zeta$.** `Five/Cyclotomic.lean`, `Five/Labels.lean`,
   `Five/Chord.lean` and `Ten.lean` each declare a local notation for $\zeta = \exp(2\pi i/5)$;
   one scoped notation in `TDCSG.Five` would replace them.
8. **Mathlib candidates.** The two `TDCSG/ForMathlib` files: bounded return times of a dense cyclic
   subgroup of a compact group (`DenseRange.exists_natAbs_le_zsmul_add_mem`, with its irrational
   rotation form `Irrational.exists_abs_le_lt_norm_zsmul_add`), and walks that cross a cut only
   through leaves (`SimpleGraph.Reachable.mem_or_exists_adj_of_leaf`). Upstream, the first could
   instead be phrased through an `AddAction.IsMinimal` instance for a dense cyclic subgroup, which
   would reduce it to `IsCompact.exists_finite_cover_vadd`.

## Other open questions

1. **The rank conjecture for $n = 7$.** The exact threshold data stop just short of a second period
   of the origin's pattern; testing rank 2 needs deeper orbits (some $2 \cdot 10^9$ points) or a seed
   whose orbit grows through many thresholds ([`rank-conjecture.md`](rank-conjecture.md)).
2. **The large-$n$ table.** Whether the paper's large-$n$ critical radii are true critical radii or the
   onset of very large finite orbits is undetermined; orbits at the paper's scale need a deeper
   engine ([`large-n-table.md`](large-n-table.md)).

3. **Attainment for unequal rotation orders.** For matching orders and equal radii, a finite
   orbit bounds the sizes of nearby orbits uniformly for a small radius increase. Compactness gives
   a uniform bound if every orbit is finite. Consequently, whenever the set of infinite-group
   radii is nonempty, there is an infinite orbit at the group-level critical radius and a seed for
   such an orbit on a disk boundary. Extending the result to unequal orders would use the common
   group of roots of unity generated by both rotation factors. [Lean proof for matching orders](../TDCSG/CriticalRadius/Attainment.lean)
4. **Algebraicity from enclosing disks.** At an infinite-orbit seed, pull back the disk centers
   along the affine maps realizing active disk tests. The resulting centers are algebraic, and
   their least enclosing radius is the critical radius. The closure of the set of centers may
   contain transcendental points. Three distinct algebraic points on the boundary, or an
   antipodal algebraic pair, suffice to show that the radius is algebraic.
   [Lean reduction to an enclosing disk](../TDCSG/CriticalRadius/EnclosingDisk.lean)

   For orders admitting an infinite group, Lean proves algebraic bounds on both sides of the
   critical radius. The threshold for reaching more than $k+1$ affine frames is the least
   radius enclosing a finite set of algebraic points for a suitable choice of frames. These
   thresholds are algebraic and increase to $r_c(n)$.
   [Frame thresholds](../TDCSG/CriticalRadius/FrameThreshold.lean)

   Two reachable frames with the same rotation factor witness a translation. If side shifts
   $v,w$ span a parallelogram containing a shift $d$ of infinite order modulo
   $\mathbb Z v + \mathbb Z w$, then repeated addition of $d$, reducing by $v$ and $w$ after
   each step, gives infinitely many orbit points. For frame radius $s$, the added margin
   $2(|v|+|w|)$ keeps those steps active. The resulting radius is algebraic when $s$ is algebraic.
   [Three-shift certificate](../TDCSG/CriticalRadius/FrameTile.lean)

   Conversely, compactness and the finite set of rotation factors give arbitrarily small
   nonzero shifts in any infinite orbit. The shifts are algebraic integers. Twice the real
   determinant of two integral vectors is integral, so a fixed integer multiplier clears the
   denominator in the two coordinates relative to any fixed pair of nonparallel integral
   directions. A sufficiently small nonzero shift cannot have two rational coordinates, since
   both scaled coordinates would be integers of absolute value below one. When all small
   shifts are collinear, the displacement has zero coordinate in an auxiliary transverse
   direction, and the certificate uses a zero second side. At $r_c(n)$ these certificates have
   arbitrarily short sides. Increasing the frame radius slightly to a rational number gives
   algebraic upper bounds arbitrarily close to $r_c(n)$.
   [Converse and infimum](../TDCSG/CriticalRadius/FrameTileConverse.lean)

   The common limit still needs an algebraicity argument. One route is to seek an attained
   finite witness for the enclosing radius. Another is to bound the arithmetic height of
   approximating witnesses, which controls the size of their algebraic coefficients as well
   as their degree. A degree bound by itself permits limits such as those of rational
   approximations to transcendental numbers.

5. **A lower bound from consecutive turns inside the lens.** Let
   $\zeta = \exp(-2\pi i/n)$ and $g(n) = |2-\zeta|$. The points of any one generator cycle in the
   lens can be joined by consecutive turns in the lens. An infinite group has an infinite-orbit
   lens point $z$ at which both forward turns or both inverse turns stay in the lens.
   In the forward case, for left and right rotations $A$ and $B$,
   $|Az-1|^2+|Bz+1|^2=2(|z|^2+g(n)^2)$, and the inverse turns give the same identity.
   Thus $|z|^2\le r^2-g(n)^2$, giving $g(n)\le r_c(n)$ whenever the set of
   infinite-group radii is nonempty. Equality holds exactly when the origin has an infinite
   orbit at $g(n)$. Since $g(n)$ is algebraic, only the remaining orders where this orbit is
   finite require an algebraicity proof.
   [Lens turns](../TDCSG/CriticalRadius/LensTurns.lean) ·
   [Lower bound and equality criterion](../TDCSG/CriticalRadius/LensBranch.lean) ·
   [Remaining orders](../TDCSG/CriticalRadius/Nonempty.lean)

   At $g(n)$ only the origin can have both forward turns stay in the lens, and the same holds
   for inverse turns. A finite symmetric lens set with a forward and a backward neighbor at
   every point therefore contains all lens transitions from its points. The finitely many
   full rotation cycles through that set contain each of its orbits.

   For $n=7$, the polygon $H(1-u)$ with $H=(1-\zeta)/(1+\zeta)$ and $u^{14}=1$
   lies in the lens. The map $z\mapsto -Az$ acts on its parameter by $u\mapsto -\zeta u$.
   For $n=4m$ with odd $m\ge3$, use the polygon $h(1-u)$ with
   $h=1/\cos(2\pi/n)-1$ and $u^m=1$. The map $z\mapsto -B(Az)$ acts by
   $u\mapsto -\zeta^2u$, and the polygon and its image under $A$ lie in the lens.
   In each case adding the negatives yields the symmetric set and its forward and backward
   turns. The origin orbit is therefore finite and $g(n)<r_c(n)$ at those orders.
   [Finite lens cycles](../TDCSG/CriticalRadius/LensCycles.lean)

   **Quantitative gap for $n=4m$ with $m$ odd.** Seek a constant $c>0$
   with $r_c(n)^2-g(n)^2\ge c\theta^{10}$ for $\theta=2\pi/n$.
   Write $\delta=r^2-g(n)^2$. The branching tests on an infinite-orbit
   lens point $z$ give $|z|\le\sqrt\delta$ and
   $|\operatorname{Re}z|=O(\theta\sqrt\delta+\delta)$. The latter bound
   follows by expanding the two squared tests and using that their
   opposite linear terms have real coefficient $1+O(\theta)$ and
   imaginary coefficient $O(\theta)$.

   In the finite enclosure $X\cup A(X)$ at $g(n)$, replace each
   $v=h(1-u)\in X$ by the candidates $v\pm uz$ and each $Av$ by
   $Av\pm\zeta uz$. Include their negatives and retain the candidates
   in the lens at $r$. The affine maps $A$ and $J=-BA$ transport the
   perturbations with the same root multipliers as the original
   polygon. The remaining task is to verify that the other forward
   and inverse lens turns either leave the lens or stay in this
   finite set.

   For a nonzero $v$, the squared test for the other turn at the base
   point exceeds $g(n)^2$ by at least $2|v|^2$, using the sum identity
   and the valid polygon turn. The perturbation to either test is
   $O((\theta+|1-u|)\sqrt\delta+\delta)$. Since
   $h\asymp\theta^2$ and $|1-u|\ge c_1\theta$ for $u\ne1$, this is
   smaller than the base margin if $\sqrt\delta\le c_2\theta^5$.
   At $Av$ the base norm is bounded below by a constant times
   $\theta$, so the turn exclusion has a larger margin. At the
   base point $v=0$, the reflected candidates cover both turns.
   Checking the enclosure at the enlarged lens would give a
   candidate lower-gap theorem to formalize in Lean.
   [Branching tests](../TDCSG/CriticalRadius/LensBranch.lean) ·
   [Polygon enclosure](../TDCSG/CriticalRadius/LensCycles.lean)

6. **Asymptotic upper bounds.** For every order $n\ge25$, Lean proves
   $r_c(n)\le g(n)+272t^4$ and the algebraicity of the upper bound, where
   $q=\exp(-2\pi i/n)$ and $t=|1-q|$.

   The blocks $ABBA$ and $BAAB$ act as $Q_\pm(z)=q^4z\pm d$, where
   $d=(q^2-1)(1-q)^2$ and $|d|\le2t^3$. After $j$ blocks from zero, the point $z$ satisfies
   $|z|\le2jt^3$ and $|\operatorname{Re} z|\le4j^2t^4$. The real-part bound uses
   $q^4\overline d=-d$. For four blocks, these estimates bound each disk test by
   $g(n)+208t^4$.

   Write $Z=q^4$. Differences of four-block endpoints, divided by their common orientation
   $Z^4$, give shifts $2dP(Z)/Z^4$ and $2dQ(Z)/Z^4$, where
   $P(Z)=(Z-1)(Z^2+1)$ and $Q(Z)=Z(Z-1)$. The ratio $Z+Z^{-1}=2\cos(8\pi/n)$ is an
   algebraic integer strictly between one and two, hence irrational. The shifts give a
   frame tile with a zero second side. The tile adds at most $64t^4$ to the radius.
   [Uniform upper bound](../TDCSG/CriticalRadius/UniformUpperBound.lean)

   A written proof uses three long returns joined by two-step connections to obtain
   $0\le r_c(n)-g(n)=O(n^{-6})$. The returns give two irrationally related translations
   on a bounded segment, with a sixth-order margin in every disk test. Thus for
   $\theta=2\pi/n$, $r_c(n)=1+\theta^2-7\theta^4/12+O(\theta^6)$. Formalize the long
   return construction in Lean.
   [Written proof](long-lens-returns.md)

7. **Strict orbits and splitting at the critical radius.** A strict orbit uses only
   turns at points strictly inside their disks. Lean proves that an infinite equal-order,
   equal-radius group has uncountably many seeds whose infinite orbits avoid both boundary
   circles. In particular it has infinite strict orbits, including at the critical radius
   when the group there is infinite. The proof uses an inclusion-minimal compact set with
   infinite restricted orbits and a Baire category argument on that set.
   [Restricted orbits](../TDCSG/CriticalRadius/RestrictedOrbit.lean) ·
   [Boundary-free orbits](../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean)

   A full orbit meeting the boundary is a union of strict orbits rooted at its finitely
   many boundary points.
   A transcendental seed also gives unique affine representatives of its orbit points,
   which transport its strict moves to nearby seeds and radii. If $r_c(n)$ is
   transcendental, every displacement of an infinite strict-orbit seed has a limiting
   contact that the displacement moves to or beyond its disk boundary. The contact's
   full orbit contains two disjoint infinite strict orbits rooted on the boundary.
   Ruling out such a split at the critical radius would imply algebraicity.
   [Strict orbit decomposition](../TDCSG/CriticalRadius/StrictOrbit.lean) ·
   [Orbit transport](../TDCSG/CriticalRadius/OrbitTransport.lean) ·
   [Directional split contacts](../TDCSG/CriticalRadius/StrictSplit.lean)

   At every critical radius with an infinite strict orbit, the directional contact has an
   infinite full orbit and either a strict split or a frame collision, where two distinct
   reachable affine maps agree at the contact. A boundary frame collision forces
   $n r_c(n)/2$ to be an algebraic integer and $r_c(n)^2$ to lie in the cyclotomic field.
   The fivefold critical radius is algebraic and has a strict split, so ruling out strict
   splits as a general route to algebraicity fails already at order five.
   [Frame collision arithmetic](../TDCSG/CriticalRadius/FrameCollision.lean) ·
   [Fivefold split](../TDCSG/CriticalRadius/SplitExamples.lean)

   Pulling the disk centers back through the limiting frames gives offsets on the circle of
   radius $r_c(n)$ about zero. If the radius is transcendental, the directional result says
   that every open disk of that radius misses at least one offset. Consequently two of the
   offsets have a transcendental chord length. To prove the radius algebraic, it suffices
   to show that all such chord lengths for one infinite strict-orbit seed are algebraic.
   Establishing this for the remaining orders would prove universal algebraicity.
   [Chord criterion](../TDCSG/CriticalRadius/SplitContacts.lean) ·
   [Algebraicity statement](../TDCSG/CriticalRadius/AlgebraicityStatement.lean)

   For $n=7$, sine-coefficient corrections of size at most four place each of several complete
   finite physical components in one component of the first three-length interval walk
   at subcritical widths, for all seven coordinate rotations. The test that also requires
   extensions across each edge within a small fixed number of interval steps already fails
   at the third scale for corrections of size eight and distance 64. A universal edge rule
   based only on height and layer is impossible. An all-scales correction bound that uses
   the transverse coordinate or additional state could give a lower bound when applied
   in two rotated coordinates. The cutoff would have to be below the candidate because
   an infinite orbit already occurs below it.
   [Close-pair proof](seven-close-pair.md) · [Projected correction tests](seven-candidate.md#projected-corrections-below-the-candidate-radius)

8. **Coset covers of critical switch walks.** A finite coset cover of an infinite-range
   switch walk at the critical radius gives a monic quadratic for its squared radius
   over the rotation field if the cover has bounded auxiliary offsets and a jointly
   proper integer height. For $n>2$, the rational degree of the radius is at most
   twice the degree of the rotation field. Joint density in the plane with the
   auxiliary coordinates gives three contacts. In positive auxiliary dimension,
   under joint density each proper-height coset in the plane meets such a walk in
   only finitely many distinct centers. Every larger radius has a cover with a proper
   integer height in the plane, including the order-seven candidate. Can critical walks
   at the unresolved orders be constructed with either type of cover? For a lifted lattice
   walk confined to a bounded tube around an irrational line, seek the coordinate maps
   in the smallest subspace spanned by rational vectors that contains the line.
   [Coset threshold and order-seven consequences](coset-threshold.md) ·
   [Bounded transverse offsets](strip-persistence.md#bounded-transverse-offsets)

   **The small difference threshold.** Uniformly bounded height steps and
   $|T-T|\le C|\pi(T)|$ for arbitrary prefix lengths are equivalent to a bounded
   transverse cover at the same radius. Compression makes this equivalent to the
   existence of an injective walk with a finite planar proper-height cover. The
   remaining question is whether any of these conditions holds at $r_c(n)$ for
   the unresolved orders.
   [Small difference threshold and proofs](small-differences.md) ·
   [Transverse compression](transverse-compression.md)

   **Displacements along critical walks.** For an injective critical switch walk,
   let $D_j(m)=\{a_{i+j}-a_i:0\le i\le m-j\}$ be its displacements along
   length-$j$ subpaths of the first $m$ steps. At a hypothetical transcendental
   critical radius, $m^{-1}\sum_{j=1}^m |D_j(m)|$ tends to infinity uniformly
   over the walks. Formalize this consequence by taking $b_i=i$. Then
   $|\pi(T)|=m+1$ and $|T-T|=1+2\sum_{j=1}^m|D_j(m)|$. If one uniform bound
   held along an unbounded sequence of lengths with a possibly different
   critical walk at each length, those prefixes would give critical membership
   in `smallDifferenceRadii n`.

   For one infinite-range walk, a uniform count on a set of lags of positive
   upper density gives a uniform count at every lag. The radii admitting such
   a walk are exactly the bounded coset and small difference radii. For long
   finite prefixes, ask whether a fixed positive proportion of lengths $j\le m$
   with bounded $|D_j(m)|$ suffices to construct a limit walk with the same
   property.
   [Lean prefix criterion](../TDCSG/CriticalRadius/SmallDifferenceThreshold.lean) ·
   [Lag displacement criterion and proof](lag-walks.md)

   **Endpoint membership at quartic orders.** The finite lists of return words
   at orders $5,8,10,12$ give infinitely many chord parameters at the exact
   critical radii. The pulled-back centres lie on finitely many lines. Each
   line gives a coset of a subgroup of rank at most two with a proper integer
   height, so the finite-family cover theorem gives a walk covered by finitely
   many cosets of a single nondense subgroup. Both prefix thresholds are
   attained at these four orders.
   [Quartic cover construction](coset-threshold.md#attainment-at-quartic-orders) ·
   [Lean endpoint theorems](../TDCSG/CriticalRadius/QuarticReturns.lean)

   **Intervals of infinite-orbit seeds at a fixed radius.** At any matching
   order and radius, an algebraic slice walk gives an open segment of seeds
   with infinite orbits. One finite list of rotation words gives infinitely
   many returns to the segment's line from every seed. At the exact critical
   radius, such walks are known for the four quartic orders. For order seven,
   excluding such segments at $r_c(7)$ would exclude algebraic slice walks
   there.
   [Chord equivalence and segment theorem](../TDCSG/CriticalRadius/SliceChord.lean) ·
   [Interval-slice proof and order classification](interval-slices.md)

   With arbitrary real shifts, the fixed-window bound $M$ on finite component
   sizes also gives an open interval of roots in infinite components. An
   injective ray meets only finitely many endpoint vertices. A path of more
   than $M$ vertices from its tail lies strictly inside the windows and
   survives all sufficiently small translations. The bounded-return theorem
   strengthens this conclusion for the switch graph's algebraic shifts.
   [Uniform bound on finite components](../TDCSG/CriticalRadius/IntervalAnchors.lean)

   A question about cycles in these graphs is whether a cycle with zero signed
   traversal count for each edge type decomposes into cycles already present
   on the two sides of an endpoint event. The cumulative sum of the signed
   cycle along each edge is supported in that edge's interval. Translations
   commute with taking these sums, so the resulting flow still has zero
   divergence.

   **Critical widths by shortest-length subtraction.** For a finite set of
   positive lengths, subtraction of a shortest length preserves the existence
   of an infinite interval component under the corresponding reduction of
   the width. Lean proves that the critical width is in the rational span of
   the lengths and that the component of zero is infinite at that width. The
   proof minimizes the length count and then the size of a finite component
   at a comparison width. An invariant offset relates the comparison widths
   across subtraction. The disk-orbit criterion also needs finite chains
   covering the entire starting range for each length shorter than the width.
   Whether restricted first-return domains supply those chains at unresolved
   orders remains open.
   [Critical widths and covered interval walks](interval-walks.md)

9. **Renormalization by the axes of two reflections.** Let $n\ge5$, $t=\tan(\pi/n)$
   and $\zeta=\exp(2\pi i/n)$. In the physical coordinate $p=2z-1$ the axes of
   $A$ and $B$ meet at $it$. The chart $y=ip/t$ exchanges the formulas for $A$
   and $C$ and takes $B$ to
   $$y\longmapsto-\zeta\,\overline{y+1}-1.$$
   The transformed physical lens $L'$ is given by
   $$t^2|y|^2+2t|\operatorname{Im}y|\le r^2-1,$$
   where $r$ is the physical radius. The transformed three-disk region is
   $L'\cap B(L')$ with $B$ written in this chart.

   The factor $-\zeta$ has order $m=2n/\gcd(n-2,4)$. Alternating the
   transformed $A,B$ in the unrestricted group gives a rotation about $-1$
   with factor $-\zeta$. A power gives the rotation through $2\pi/m$, which
   composed with $A$ gives the reflection about the line of angle $\pi/m$
   through $-1$. Characterize the induced domains by checking every
   intermediate disk condition in the alternating word.

   At $n=7$ the next order is $m=14$. The two factors satisfy
   $\tan(\pi/7)\tan(\pi/14)=\sec(\pi/7)-1=1+4\cos(4\pi/7)$.
   The latter equality follows from the sum of the seventh roots of unity.
   This algebraic identity gives the scale $e$ in the four-word certificate.
   Admissibility of the induced words remains open.
   [Three-reflection reduction](../TDCSG/CriticalRadius/ThreeReflections.lean) ·
   [Four-word certificate](seven-upper.md)

10. **Homothetic covers from substitution blocks.** Suppose a labelled infinite walk
    reproduces itself by expanding each occurrence of a label $k$ into a fixed block
    of labels. If a vertex at $a_i$ with label $k$ gives a vertex at $b+t a_i$ at each
    place of the block, with $b$ and $0<t<1$ depending only on $k$ and that place,
    group the vertices by equal label. For each source label and block place, its
    affine image of the source set lies in the target label's set. Every vertex
    belongs to an image or to a finite initial set if only finitely many vertices
    precede the expanded blocks. These are the conditions for a finite homothetic
    cover.

    At order seven, two expansions in the certificate charts have linear part
    $(eM)^2=e^2$, since $M=-C$ with $C$ complex conjugation. Check whether the
    expanded paths give one compatible labelled infinite switch walk whose block
    positions satisfy the required rule. Applying the critical-radius theorem
    would additionally require a walk at the critical radius.
    [Four-word certificate](seven-upper.md#domains-and-induction) ·
    [Homothetic cover criterion](homothetic-walk.md)

11. **Collinear sequences inside homothetic covers.** In a finite homothetic cover
    of an infinite set, start with an infinite member and follow incoming maps
    from infinite members. At least one such map is available at each step, since
    there are finitely many images and exceptions. A repeated member gives a cycle
    whose composed positive contraction maps that infinite member into itself.
    Iterating from a point distinct from the contraction's fixed point gives
    infinitely many bounded, distinct points on one real line. If a finite family of
    dense proper-height cosets covered them, one coset would contain infinitely
    many of the points. Subtract one of them to obtain an infinite bounded
    intersection of its subgroup with a line through zero, which the dense
    subgroup theorem excludes. Explore this compatibility obstruction in Lean.
    [Dense subgroup theorem](../TDCSG/CriticalRadius/DenseHeight.lean) ·
    [Homothetic cover criterion](homothetic-walk.md)

12. **Folded potentials and average signed switches.** For matching orders, a
    single bounded folded potential for the weights of any fixed rational linear
    functional with $f(1)=1$ characterizes finiteness. At prime orders the unit
    weight also gives this equivalence. At the order-seven candidate an injective walk
    violates signed switch balance, so a sufficiently small positive error tolerance
    excludes bounded unit-weight potentials there.
    [Folded potentials](folded-potentials.md) · [Supercritical coset cover](coset-threshold.md)

    - **Smoothing on a smaller disk.** If a bounded measurable exact potential
      exists at a radius $s>r$, extend it by zero and convolve with an even smooth
      kernel of mass one supported in a disk of radius less than $(s-r)/2$.
      For a valid switch at radius $r$, the translated endpoints $z-t$ and
      $\zeta^k-z+t$ stay inside the larger disk and still form a switch.
      Evenness of the kernel pairs the two integrals, so the convolution is a
      continuous exact solution on the smaller disk. Seek polynomial
      approximations with certified uniform error on the disk. To address
      measurability, try expressing the centered value as a maximum of signed
      weight sums over admissible words of bounded length. Each word has a
      closed disk-test domain.
      [Centering proof](../TDCSG/CriticalRadius/CenteredPotential.lean)

13. **Reduced graph on the order-seven contact neighborhoods.** Take two
    neighborhoods exchanged by $B$ and identify their copies by $B$. For instance,
    use contact balls of radius $0.004$, so the cutoff cover proves finiteness of
    the outside components.
    Keep an edge for every first return, with the domain given by the full disk
    predicates along its word and the exclusion of intermediate gate visits.
    This preserves reachability between gate hits and accounts for paths through
    the finite outside components.

    Use this graph to diagnose descent at the candidate and to test the method at
    smaller radii. Test whether its edge maps and domains absorb the descaled first
    returns. Where a descaled return has no lift, add the necessary map on its
    descaled domain and repeat the test for the enlarged graph. At each enlargement, check finite branching, outside and
    cutoff finiteness, and whether the lifts meet the required height floor.
    Closure and these checks must hold across the full domains, including their
    boundaries. At the candidate the strict upper bound rules out simultaneous
    satisfaction of the descent hypotheses. Exact misses from the infinite contact
    component give tests for the first enlargements.
    [Infinite contact obstructions](seven-induction.md#exact-obstructions-on-the-infinite-contact-component) ·
    [Cutoff covers](seven-induction.md#finite-covers-for-the-cutoff)

14. **First returns with radius weights at high orders.** Fix a gate independently
    of the radius and enumerate a finite collection of reversible first-return
    paths. At a fixed seed, store each path's least admissible radius, given by the
    largest required disk radius along the path. Keep the affine map as well as
    its value at the seed so searches retain pairs with distinct rotational parts.
    Sorting the edge weights and merging connected components at each weight
    would show where the enumerated components join, including ties at the closed
    disk boundary. Search the resulting components for pairs of close endpoints
    whose relative rotation generates the required turn. A certified pair of
    words and an available model infinite orbit at the same order could give
    a radius upper bound via the close-pair criterion.

    Approximate coordinates may guide enumeration. Certified merge radii need
    exact comparisons, including equality, and the upper bound needs certified
    validity of the recorded words and a nonzero gap with sufficient margin.
    A finite graph describes only the enumerated paths. A lower bound would
    additionally require a proof that the graph accounts for all relevant paths.
    The current close-pair theorem uses matching rotation orders. For each order
    $n$, check that the exponent of the relative rotation is coprime to $n$.
    Unequal orders require a separate argument.
    [Lean close-pair criterion](../TDCSG/CriticalRadius/LocalCopy.lean) ·
    [Order-seven application](seven-close-pair.md)

## Ideas about dense coset walks and critical contacts

1. **Continuous separation at the critical radius.** At every radius $s>r_c$,
   a ball of radius $s-r_c$ consists entirely of seeds whose strict orbit closure
   contains uncountably many points of the open disks. The supremum for almost
   everywhere separation by continuous invariants is $r_c$. At $s=r_c$ itself,
   uncountably many seeds with infinite strict orbits fail separation. Do they
   have positive area? Away from a null set, the points with infinite strict
   orbits are exactly those where continuous separation fails. A recurrent ray
   gives a perfect set of limiting evaluations, but a perfect set can have zero area.

   **At the threshold itself.** The
   [lines and tubes theorem](../TDCSG/Family/FrameReturnTube.lean)
   gives a finite line cover when independent small shifts fail at an
   infinite seed. Independent small shifts at all larger radii give
   closed balls in the larger **full** orbit closures. The
   [strict closure theorem](strict-thickening.md) identifies a common
   **strict** orbit closure throughout the open neighbourhood of a
   minimal strict set $K$ without a finite line cover. Its radius is the
   increase in disk radius. When finitely many lines cover $K$, the
   set itself is a finite union of segments. Which properties of the
   open classes persist at the critical radius in the case without a
   finite line cover? In the segment case, can one force a point
   satisfying the [odd-degree criterion](strict-thickening.md#algebraicity-in-the-segment-case)?
   [Orbit closures](../TDCSG/CriticalRadius/RayOrbitClosure.lean) ·
   [Separation theorem](../TDCSG/CriticalRadius/InvariantSeparation.lean) ·
   [Regularity scale, §8](proofs/regularity-scale.md)

   **Crossings in a finite union of segments.** The
   [crossing and contact theorems](segment-crossings.md) in Lean show
   that a minimal strict set $K$ covered by finitely many lines at a
   transcendental critical radius $R$ has at most two arms at each point.
   All bends have the same unoriented angle. A bend forces a pair of
   opposite-sign boundary heights with algebraic sum of half-widths.
   Are these heights compatible with the two inward contacts at a bend?

   **The angle between the arms and the distance between contacts.**
   This argument is unformalized. Fix a seed $p$ as in the
   [crossing theorem](segment-crossings.md#limiting-frames-and-the-critical-radius),
   with unit direction $V$ for its short shifts. At a bend $z$ take
   frame directions $A=\alpha V$, $B=\beta V$ parallel to the arms and
   algebraic contact centres $c,d$, each entered by just one arm.
   The perpendicular bisector of $c,d$ and the equation fixing
   $\operatorname{Im}(z/A)-\operatorname{Im}(z/B)$ are real lines with
   algebraic coefficients through $z$. They must coincide, since
   otherwise $z$ and hence $R$ would be algebraic. Their normals give
   $c-d\parallel i(A-B)\parallel A+B$. The projections of $A,B$ on
   $A+B$ have the same positive sign. The arm entering just the disk
   at $c$ has positive projection on $c-d$, and the other arm has
   negative projection. So the cosine of the actual opening angle
   should be $-\rho$, where $\rho=\operatorname{Re}(\alpha/\beta)$
   is common to all bends.

   Write $z=(c+d)/2+it(A+B)$ with $t$ real. For the fixed seed height
   $h=\operatorname{Im}(p/V)$, the projection relation gives
   $(1+\rho)t=h-k$ with $k$ algebraic. Hence
   $R^2=|c-d|^2/4+2(h-k)^2/(1+\rho)$. Comparing two bends gives a
   linear relation in the transcendental $h$, so first $k$ and then
   the contact separation $|c-d|$ should be common to all bends.

   **Uniform trapping near a rigid minimal set.** Each rigid minimal
   set has an [open invariant neighborhood](segment-invariance.md#open-invariant-neighborhoods)
   at a larger radius. The neighborhood carries a continuous transverse
   displacement preserved by the moves, and each level lies on finitely
   many lines. The [direction atlas theorem](segment-invariance.md#direction-classes-and-a-shorter-reduction)
   extends this to every infinite critical seed if independent
   arbitrarily short shifts are absent at all such seeds and the
   radius is transcendental. Compactness gives uniform line-count and
   spin return bounds at a common larger radius. Can the chart
   structure force an algebraic point, or a point of odd degree in a
   larger orbit closure?

   **An injective ray with interior in its centre closure.** The
   [disk-density theorem](switch-disks.md) allows repeated vertices.
   Try unfolding a fixed finite set of short shifts into switch paths
   with common start and finish labels. Choose an additive integer
   height on their displacements so that every shift raises this height
   and their nonnegative integer sums are dense in the plane. One way
   to get both properties is to orient a rational basis of short shifts
   so that it has a real linear relation with all coefficients positive.
   Rounding growing multiples of that relation close to integers would
   allow the nonnegative sums to approximate every integer combination.

   Keep the paths inside the radius slack, using bounded rounding
   paths to make their endpoints accumulate on a disk in every tail.
   The finite family of switch paths gives a uniform bound on the
   height excursions inside each path. The rising heights at the
   endpoints would then bound the number of steps between two visits
   to the same vertex. Erasing loops would leave an injective ray.
   Each discarded vertex would be within a bounded number of switch
   steps of a retained vertex, so finitely many translates of the
   ray's centre closure would cover the disk. The Baire category
   theorem would give interior in the ray's centre closure.

   **Fixed subgroups above a radius.** The
   [stable shift space](stable-shifts.md) gives one proper-height
   subgroup for all radii above an infinite seed. When independent
   arbitrarily short shifts are available and $4\nmid\varphi(n)$,
   a dense subgroup is available. A primitive squared spin phase
   forces the whole rotation field into the stable space at larger
   radii, which supplies a dense subgroup when $\varphi(n)>4$.
   A quantifier exchange also fixes the seed and the subgroup when
   covered rays exist at each larger radius with those choices
   varying.

   **The four-dimensional exceptional space.** If the
   [dense-triple argument](stable-shifts.md#dense-triples-from-independent-small-shifts)
   encounters a real quadratic ratio $\tau$, it gives nonparallel
   $u,x$ with $u,x,\tau u,\tau x$ in the stable space. Under the
   absence of a dense triple, every coordinate pair $(a,b)$ in that
   basis should lie in $\mathbb Q(\tau)^2$. In $\mathbb R/\mathbb Q$,
   if $[a]$ is independent of $[\tau]$, the pair $(a,b)$ forces
   $[b]$ proportional to $[a]$, and testing $(a,b+\tau)$ contradicts
   that dependence. Testing $(a+\tau,b)$ gives the other coordinate
   constraint. This would make the exceptional space exactly
   four-dimensional over $\mathbb Q$. Can transporting these spaces
   between nearby seeds force invariance under a rotation of rational
   degree greater than four?

   **A rate for the coset budget.** The [least radii for fixed
   budgets](coset-budget.md) are algebraic of uniformly bounded degree.
   How many cosets suffice at $R+\delta$, where $R=r_c(n)$? The proposed
   bound $O_n(\delta^{-p})$ with $p=2\varphi(n)-4$ is outside Lean.

   Take the first $L$ states of an injective critical ray, with $L$
   just above a sufficiently large constant times $\delta^{-p}$. Use
   cells of diameter below $\delta/3$ with the physical centre included
   in the label. Apply the [short period construction](polynomial-convergence.md#short-generators)
   to this connected prefix. If the differences of states within each
   cell, taken together, have equal rational rank and real span dimension,
   the [counting bound](polynomial-convergence.md#counting-states) should
   contradict the choice of $L$. Check the count for a finite path
   without assuming it is a whole component.

   Otherwise choose a real basis $v,w$ from the actual differences,
   padding with zero in dimension one. Choose a further difference $d$
   of infinite order modulo their integer span. The coefficient of $d$
   is a proper height on the generated subgroup, since its kernel is
   discrete. By [bounded steps](../TDCSG/ForMathlib/BoundedSteps.lean)
   there are infinitely many reachable translations of norm below
   $\delta$ using signed steps $v,w,d$ within that bound. Consecutive
   translated copies of the prefix meet at the pair of states realizing
   the step. The copies fit at $R+\delta$ and use only the original
   $L$ representatives modulo this subgroup. This route allows the
   subgroup to depend on $\delta$. Can one obtain a rate with a single
   subgroup fixed across all margins?

   **Conserved measures on a critical interval forest.** A written
   argument shows that a finite conserved signed measure on the edge
   occurrences is determined by its total signed mass on each edge
   type, when the closed occurrence graph is a forest and every
   positive erosion has uniformly finite components. Formalize the
   continuous flow argument and check which critical interval
   systems meet these hypotheses.
   [Continuous flows on interval forests](interval-flow.md)

   **Polynomial zero sets on minimal strict sets.** Try to extend the
   [polynomial patch theorem](../TDCSG/CriticalRadius/PolynomialPatch.lean)
   from minimal compact restrictions to minimal strict sets. The
   following argument for strict sets remains to be formalized.

   First suppose a nonempty relatively open patch of $K$ lies on
   finitely many lines. By the [uniform visit bound](../TDCSG/CriticalRadius/MinimalAvoidance.lean),
   every point of a dense infinite strict orbit can reach the patch
   by a strict word of bounded length. Pull back the lines by the
   finitely many possible affine maps. Their union is closed and covers
   the dense orbit, so it covers $K$.

   Suppose now $K$ has no finite line cover. If a nonzero polynomial
   in the two real coordinates vanishes on a nonempty relatively open
   patch, choose such a polynomial $P$ of least degree over all patches.
   Group the hits of a dense strict orbit in that patch by the
   multiplier of the word from its seed. Some group contains three
   noncollinear points, since otherwise finitely many lines would
   cover the patch. Pair the first word with each of the others.
   The differences of their translation terms are independent.

   All three strict words still land in the patch on a relatively open
   neighbourhood of the seed. The first word maps this neighbourhood
   onto a relatively open set in $K$ by strict reversibility. For each
   difference $v$ from the first image to one of the other two, the
   polynomial $P(z+v)-P(z)$ vanishes there. It has smaller degree
   unless it is zero, so it vanishes identically. Two independent periods
   force a polynomial to be constant, a contradiction. Applying the
   Baire category theorem to the countably many nonzero polynomials
   over the real algebraic numbers would give a dense set of seeds with
   algebraically independent coordinates in $K$.

2. **Direction and coset bounds for order seven.** At physical radius at most
   $1.6236$, an exact finite trace forces every direction in each 45-step
   injective alternating path. A second trace rules out the seven indicators
   supplied by a four-coset cover, so a finite cover by a subgroup with a
   proper integer height requires at least five translates at these radii.
   With a dense covering subgroup the four-translate bound holds through
   radius $1.7$. Can the five-translate lower bound be extended to larger
   radii? Can five translates cover an infinite-range switch walk at the
   certified upper bound $1.623576492$?
   [Exact traces and coset bounds](seven-two-cosets.md)

   **Parallel line covers.** At order seven and radius at most $1.6236$,
   including the critical radius, an infinite-range switch walk visits at
   least five lines in every direction. For a direction $V\ne 0$ and a
   primitive seventh root $q$, the two projections $\operatorname{Im}(z/V)$
   and $\operatorname{Im}(qz/V)$ are jointly injective. If two vectors
   generated a common nonzero integer multiple of all seven projected
   direction displacements, then six rationally independent vectors
   would lie in a product of two spaces of dimension at most two.
   The resulting direction rank bound gives
   the seven indicators used by the four-coset certificate. For a finite
   cover by arbitrary lines, a tail of an injective subwalk uses parallel
   lines from the cover, so the cover contains five distinct parallel lines.
   [Five-line bound](../TDCSG/CriticalRadius/SevenLines.lean) ·
   [Indicator construction](../TDCSG/CriticalRadius/SevenCosetIndicators.lean)

3. **Critical contacts beyond strip persistence.** A dense coset walk
   at the critical radius yields finitely many reachable contacts that
   isolate a point in an infinite orbit. The written switch-tree argument
   has the same conclusion under an interior condition on recurrent
   position sets. Which recurrent families at unresolved orders meet
   this condition?
   [Lean strip isolation](../TDCSG/Family/StripIsolation.lean) ·
   [Critical dense coset walks](../TDCSG/Family/DenseIsolation.lean) ·
   [Written switch-tree argument](critical-tree-words.md)

4. **Long runs of one outer sign near the large-order threshold.** At
   $r\le|2-q|+C\theta^6$, every infinite injective folded ray has runs of
   $n/4-O(1)$ outer moves of a single relative label. In particular, every
   infinite switch walk in this radius range uses $\Omega(n)$ root
   directions, requires $\Omega(n)$ lines to cover its centres, and
   requires $\Omega(\varphi(n))$ cosets for a cover by a single subgroup
   with a proper integer height. Can the local equations at the ends of
   the long runs constrain the critical radius, or yield return words
   that certify its algebraicity? Can the run length and cover bounds be
   made sharp? [Long direction runs](long-direction-runs.md) ·
   [Folded coordinates](angular-localization.md) ·
   [Positive returns](positive-returns.md)

5. **Allow fixed radii alongside moving disks.** Lean proves
   [stability of finite disk patterns](../TDCSG/CriticalRadius/DiskStability.lean)
   for a common radius near a transcendental value. This gives
   [full invariance and density above the critical radius](strict-regions.md#extending-above-the-critical-radius)
   and a [uniform exterior bound](../TDCSG/CriticalRadius/MovingNeighborhood.lean)
   on both sides. The [mixed-radius argument](strict-regions.md#fixed-and-moving-tests)
   also allows disks with fixed algebraic radii and equality tests at
   algebraic points. Formalizing this extension would allow a fixed
   target disk or a fixed observation region in the same pattern theorem.

6. **Testing the whole rotation field with dense subgroups.** For
   $\varphi(n)>4$, can the
   [universal subgroup criterion](stable-shifts.md)
   be proved using only dense covering subgroups with a proper integer
   height? The following refinement is a proposal for formalization.

   Let $K$ be the rotation field and let $G$ be the group generated by
   the [three rotation differences](../TDCSG/CriticalRadius/SpinCosetWalk.lean).
   Write its generators as $v,w,d=av+bw$, where $v,w$ are independent
   over the reals and $1,a,b$ are independent over the rationals. For
   $x\in K$ nonzero, $xG$ is dense and inherits a proper integer height.
   It supports a ray at some radius because at a sufficiently large radius
   the stable space at the left centre is all of $K$.

   Any two rationally independent elements of $G$ should be independent
   over the reals. Expanding their determinant in the basis $v,w$
   gives a rational combination of $1,a,b$ with coefficients given up
   to sign by the three minors of the two integer coefficient vectors.
   Vanishing would make all minors zero. Consequently a subgroup of
   $xG$ of rank at most two is discrete. A ray covered by $xG$ forces
   a nondiscrete intersection of $xG$ with the stable space, so the
   intersection must have rank three. Its rational span then contains
   $xv$. As $x$ varies this tests every nonzero element of $K$.
   The [finite seed list](../TDCSG/CriticalRadius/UniformCosetWalk.lean)
   would turn those tests into a single seed with full stable space at
   every larger radius.
