# A polynomial error bound for frame thresholds

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## What Lean proves

Use closed disks centered at $-1,1$ with a **common** radius. Both orders
are at least three and $N=\operatorname{lcm}(m,n)$ is five or at least
seven. Set $e=\varphi(N)/2-1\ge1$, $F=\operatorname{firstRadius}(m,n)$
and let $R_k$ be the least radius admitting $k+2$ distinct active affine
frames at some seed. For $B\ge2$ put

$$
 C=N(1+12B)^2,\quad H_0=4C,\quad D=C(4H_0^2)^{2e}.
$$

For any real $L\ge1$, any seed $p$ and any $r\le B$, finiteness of
the orbit of **that seed** at $r+3/L$ implies at most $D L^{8e}$
frames at $r$. A seed outside both disks has just the identity frame.
Different frames can agree at $p$.

If also $B\ge F$, then

$$
 k+2>D L^{8e}\quad\Longrightarrow\quad 0<F-R_k\le3/L,
 \qquad
 k+2>D\quad\Longrightarrow\quad
 0<F-R_k\le4\left(\frac D{k+2}\right)^{1/(8e)}.
$$

Indeed the first inequality follows by contraposition at an attaining
seed. Strict positivity follows from the [mixed lower
bound](critical-mixed-frame-gap.md). For the second take $L=1$ first,
then $L=4/(F-R_k)$. Finiteness holds at the latter enlarged radius.
The elementary grid used in Lean gives a larger constant than packing
disjoint disks. At seven one can take $B=2$, $D=4375\cdot1225000000^4$
and the exponent is $1/16$. These bounds concern the frame index.
They give neither an exact value of $F_7$ nor algebraicity of a limit.

Import [FrameRate](../../TDCSG/CriticalRadius/FrameRate.lean) for
`count`, `infinite_of_count_lt`, `threshold_gap` and `upper_modulus`
in `TDCSG.CriticalRadius.FrameRate`. [FrameRateExamples](../../TDCSG/CriticalRadius/FrameRateExamples.lean)
identifies the equal-order threshold with the original `frameThreshold`
at the same index, specializes the bound to seven and checks the mixed
seed test at orders five and ten. Lean also proves the [fixed lens
reduction and uniform error bounds](critical-fixed-lens.md). The stronger
exponent and the cost of the algorithms have written proofs.

## Proof of the count bound

Put $\delta=1/L$. The offsets $x_f=b/u$ of frames $f(z)=uz+b$
lie in $\mathbb Z[\zeta_N]$. The slope is an $N$th root of unity.
Postcomposing by rotation of factor $a$ around $c=\pm1$ adds
$(au)^{-1}(c-ac)$ to the offset. Every complex embedding bounds the
modulus of this increment by two. The seed itself need not be algebraic.

**Rank.** Collect all differences $x_f-x_g$ of norm at most $\delta$
between frames of the same slope in $S$. A step by $z=x_f-x_g$
between displacements $x,x+z$ in the radius-$3\delta$ ball preserves
membership of the displaced seed in the larger orbit. Indeed both
paths replay there, with $f(p+x)=g(p+x+z)$. The reverse move follows
from equality of the two orbits. If $v,w,z\in S$ and $z$ is a real
combination of $v,w$, round the coefficients along the segment
from the origin to $(-ka,-kb,k)$ where $z=av+bw$. The
[bounded-steps lemma](../../TDCSG/ForMathlib/BoundedSteps.lean)
gives reachable displacements $iv+jw+kz$ with integer $i,j$ for
every natural $k$, staying within $\|v\|+\|w\|+\|z\|\le3\delta$.
Finiteness forces a collision, hence $z$ is a rational combination.
Choose two nonparallel members if possible. On a line use one nonzero
member and zero, and handle $S=\{0\}$ separately. Thus $S$ lies in
a rational span $P$ of a real basis of the plane. See
[FrameRateRank](../../TDCSG/CriticalRadius/FrameRateRank.lean).

**Short generators.** For an active seed, both $p$ and $f(p)$
have norm at most $1+B$, so $\|x_f\|\le2(1+B)\le3B$.
Label offsets by slope and the two floors of $2L(t+3B)$ for their
real coordinates $t$. There are at most
$Q=N(1+\lfloor12BL\rfloor)^2\le CL^2$ labels. Equal labels
force a difference in $S$. The following works for any rational
subspace $P$ containing $S$, including its exact rational span.

Say that a frame has a representative at level $j$ if its offset
equals an integral element of conjugate bound $2j-2$ modulo $P$.
Level zero is empty. The identity enters by level one. Each actual
edge increases the required level by at most one, and membership is
constant on a label. If successive levels coincide, path induction
puts every frame in that level. Hence all frames have representatives
by level $Q$, since otherwise levels one through $Q+1$ each add a new
label. No short legal word is asserted.

For an actual edge of increment $a$ and short representatives $h,h'$
at its ends, $h+a-h'$ lies in $P$ with conjugate bound at most $4Q$.
Summing along a path starting with representative zero shows that
the offset minus its representative belongs to the rational span
of these short elements. If two offsets agree modulo $P$, their
representatives differ by another such short element. Thus every
member of $S$ is in the rational span of the integral elements of $P$
of conjugate bound $H=4CL^2$, even across labels. With
$P=\operatorname{span}_{\mathbb Q} S$ this proves equality of spans.
See [FrameRateCompression](../../TDCSG/CriticalRadius/FrameRateCompression.lean).

**Separation.** All arithmetic takes place in $\mathbb Q(\zeta_N)$
of degree $2(e+1)$. For a nonzero integer of this field with
conjugate bound $M$, [CyclotomicSize](../../TDCSG/CriticalRadius/CyclotomicSize.lean)
gives $1\le |z|M^e$ by retaining the given embedding and its complex
conjugate in the absolute norm. Choose a real basis $v,w$ of conjugate
bound $H$ spanning the short elements rationally. Rational basis
exchange works since the containing rational plane has a real basis.
If the short elements are collinear, complete a nonzero one using
$1$ or $\zeta_N$.

For $[v,w]=v\bar w-\bar v w$, write $\Delta=[v,w]\ne0$.
It is integral with conjugate bound $2H^2$, so
$|\Delta|^{-1}\le (2H^2)^e$. For nonzero $z\in S$ write
$z=\alpha v+\beta w$ with rational coefficients. Determinant ratios
give $|\alpha|,|\beta|\le2H|z|/|\Delta|$. Thus every embedding
satisfies $|\tau z|\le (4H^2)^{e+1}|z|$. Applying the norm to
the integral vector $z$ and taking the $(e+1)$st root gives

$$
 |z|\ge (4H^2)^{-e}.
$$

Rational coordinates alone would not imply integrality. Here it follows
from the actual paths. The determinant used for the field norm is
the imaginary-valued bracket itself, so no adjoining of $i$ is needed.
See [FrameRateSeparation](../../TDCSG/CriticalRadius/FrameRateSeparation.lean).

**Packing.** Write $K=(4H^2)^e=(4H_0^2)^e L^{4e}\ge L$.
The grid with parameter $K$ has diameter strictly below $1/K$ in
each square. Equal labels force equal offsets by separation, hence
equal frames. Its size is at most $C K^2=D L^{8e}$. See
[FrameRatePacking](../../TDCSG/CriticalRadius/FrameRatePacking.lean).
Alternatively the points $p+x_f$ lie within $1+B$ of zero for active
seeds. Disjoint open disks of radius $1/(2K)$ at each slope give
$N(1+4BK)^2$ as a count bound, recovering the smaller coefficient
$N(1+4B(4H_0^2)^e)^2$ by area.

## A stronger exponent on paper

Keep the coarse labels and use $P=\operatorname{span}_{\mathbb Q}S$.
Put $J=(2H^2)^e$. In rank two every nonzero bracket $[z,y]$ with
$z,y\in S$ is integral and a rational multiple of $\Delta$. Since
$|\tau\Delta|/|\Delta|\le(2H^2)^{e+1}$, the same ratio bound holds
for this bracket. The norm argument gives $|[z,y]|\ge1/J$.

In a label with at least two points take a shortest nonzero difference
$z$ of length $\rho\le\delta$. Such a choice exists by the proved
count bound. Some **global** small shift $y\in S$ is nonparallel,
even if this entire label lies on a line. Consequently
$1/J\le2\rho\delta$. Sort the label into lines parallel to $z$.
The values $[z,x]$ for offsets $x$ lie on the imaginary axis in an
interval of length at most $2\rho\delta$. Distinct values differ by
at least $1/J$ because differences in the label belong to $S$.
Each line has at most $1+\delta/\rho$ points. Hence the label has
at most

$$
 (1+2\rho\delta J)(1+\delta/\rho)\le 1+6\delta^2J
$$

points. In rank one choose a nonzero short generator $v$ of $P$.
Every $z\in S$ is a rational multiple of $v$. The same norm argument
with $H$ in place of $2H^2$ gives $|z|\ge H^{-e}$ for $z\ne0$.
A label is collinear with at most $1+\delta H^e\le1+\delta^2J$
points since $\delta H^e\ge1$. Rank zero is immediate.
Multiplying by $CL^2$ gives the sharper count

$$
 D_*L^{4e},\qquad D_*=C(1+6(2H_0^2)^e).
$$

This yields the upper error $4(D_* /(k+2))^{1/(4e)}$ for $k+2>D_*$,
in particular power $1/8$ at seven. The key extra inequality is
$\rho^{-1}\le2\delta J$ in rank two. Using only the vector
separation in the line count would lose one power of $L$.

## Fixed seeds and the overlap and union radii

Let $\ell(p)=\max(|p-1|,|p+1|)$ and $f(p)$ be the least common
radius giving an infinite orbit at $p$. This is finite by universal
overlap infinitude at sufficiently large radii, and attained by local
stability of a finite orbit under small radius increases.
[Replay](../../TDCSG/Supercritical/OverlapReplay.lean) gives
$|f(p)-f(q)|\le |p-q|$. Define $f_k(p)$ by requiring $k+2$ frames
at that seed. The [short supports](critical-projection-height.md)
of depth at most $k+1$ give finitely many closed tests and attainment.
Disk replay gives the same Lipschitz bound. If $f(p)\le B$ and
$k+2>D L^{8e}$ then $0\le f(p)-f_k(p)\le 3/L$ uniformly.
Strictness at individual seeds is unnecessary.

Write $U$ for the universal overlap threshold and $T$ for the universal
closed-union threshold. Consider seeds $p$ for which the orbit at
$t=\ell(p)$ avoids the open overlap, and call this set $E$. In an
active path at radius $t$ a change of center must occur at an overlap
point. Before entering the open overlap, all overlap points lie on a
rim. A cycle about a center at distance $t$ stays on its rim. A cycle
about a closer center can meet the opposite rim only at the starting
overlap point and its conjugate, since the distinct centers are real.
When a cycle changes from one rim to another at a double-rim point,
both centers are at distance $t$.

More explicitly, for each center list all powers about it of $p,\bar p$
if $p$ lies on its rim, and of the at most two double-rim corners.
The lists are conjugation invariant. Along a run on a rim, the starting
point either belongs to that rim's list or is a corner already included.
Along an inner run all overlap points before entry are the starting
point or its conjugate. Induction therefore confines the overlap
points before entry to at most $4(m+n)$ sites. Excursions through
these sites use at most $4(m+n)^2$ points in all. A shortest path to
the open overlap has no repeated site. Testing at most $4(m+n)^2+1$
active moves detects every entry. If there is none, the entire orbit
is finite. Thus $E$ is semialgebraic over real algebraic numbers,
contains zero and satisfies $\ell(p)<U$ on $E$ by
[overlap attainment and persistence](../../TDCSG/Supercritical/OverlapMono.lean).

Take $A=\sup_E\ell$, algebraic and effectively specified by real
quantifier elimination. For either $K=\overline E$ or the compact
closed lens $\{\ell\le A\}$,

$$
 F=\min_K f,\qquad U=\max_K f,\qquad T=\max(2,U).
$$

For the minimum take a seed minimizing $\ell$ among infinite seeds in
the compact overlap at $F$. Such seeds form a nonempty closed set by
attainment, switching and continuity. Any path from this seed at its
own $\ell$ replays at $F$, so a decrease in $\ell$ contradicts the
minimum. Thus this seed belongs to $E$. For the maximum every point
of the lens has infinite orbit at $U$. For $1\le r<U$ choose a finite
orbit in the radius-$r$ overlap and minimize $\ell$ on that orbit.
The minimizing point has $\ell\le r$, belongs to $E$ by replay, and
has $f>r$. This proves the maximum by compactness without presuming
$E$ closed. [FixedLens](../../TDCSG/CriticalRadius/FixedLens.lean)
proves both extrema. The [three-block test](critical-fixed-lens.md)
sharpens the entry search to at most $3(\max(m,n)-1)$ letters.
[FixedLensFrames](../../TDCSG/CriticalRadius/FixedLensFrames.lean)
gives the same one-sided error for all three finite extrema.

## Algorithms at fixed orders

Choose an integer $B\ge\max(2,U)$ and an integer $L\ge1$. For
example, round up the [explicit upper bound](../../TDCSG/Supercritical/Existence.lean)
on $T$ from [superRadius_le_upperBound](../../TDCSG/Supercritical/Thresholds.lean).
Its denominator is positive and involves the norm of a difference of
roots of unity, so the rounding is an algebraic comparison. The
proved count cutoff is $M=\lfloor D L^{8e}\rfloor+1$. For $F$ alone,
sample an $L^{-1}$ grid covering the radius-$(B+1)$ ball with an
extra cell around the boundary. Test radii $j/L$ from zero through
$B+2$, using breadth first search of active affine frames, storing
each frame once and stopping at $M$. A first success $r_*$ is at
most $F+2/L$ by moving an attaining seed to a grid point. If $r_*\le B$
the count theorem gives $F\le r_*+3/L$. For $r_*>B$ this is automatic.
Thus $[r_*-2/L,r_*+3/L]$ is certified. Using the cutoff at $4L$
instead gives the narrower $[r_*-2/L,r_*+1/L]$.

For both extrema use the fixed lens and choose one algebraic point
per closed grid square meeting it. This can be done with intersections
of the two circles and the square edges, admissible vertices, and
the origin for a lens contained in one square. Include circle-circle
intersections and all tangencies. Equivalently minimize the first
coordinate then the second over the intersection, adding leftmost
circle points as candidates. All sample coordinates have bounded
degree and logarithmic bit height in $L$ for fixed orders. Each lens
point is within $2/L$ of a sample. At each sample the first success
lies between $f(p)-3/L$ and $f(p)+1/L$. For the minimum $a$ and
maximum $b$ of these successes, the Lipschitz estimate yields
$F\in[a-3/L,a+3/L]$ and $U\in[b-1/L,b+5/L]$. Apply $\max(2,\cdot)$
to the latter endpoints for $T$.

A visited frame has a path of length at most $M$. Its translation is
a sum of $O(M)$ signed roots of unity, with coefficients of
$O_N(\log L+1)$ bits in a fixed basis. Testing squared distances uses
real algebraic arithmetic of bounded degree after adjoining the sample
coordinates and their conjugates. Zero tests are exact. For sign tests,
clearing denominators and bounding the other conjugates in the field
norm gives inverse-polynomial separation from zero. There are $O_B(L^2)$
samples and $O_B(L)$ radii. Even a linear scan for duplicates takes
polynomial total work in $L$ at fixed orders. This does not establish
polynomial complexity in the number of requested bits.

One can also evaluate $R_k$ exactly in polynomial work in $k$ at fixed
orders. Enumerate a superset of possible pullbacks through depth $k+1$
using all sums in the fixed root basis with coefficients bounded by
$O_N(k+1)$. Form singleton, diameter and noncollinear circumcircle
candidates and run the exact frame test with cutoff $k+2$ at each.
Short support and the minimum enclosing disk guarantee one attaining
candidate. Spurious candidates cannot reduce the answer. Use squared
radii so all center coordinates as complex numbers and squared radii
stay in the rotation field. No implementation or runtime measurements
are claimed here.
