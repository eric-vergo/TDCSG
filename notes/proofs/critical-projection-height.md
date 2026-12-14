# Mixed frame thresholds and calibrated projection gaps

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Import [TDCSG.CriticalRadius.ProjectionHeight](../../TDCSG/CriticalRadius/ProjectionHeight.lean).
The results are in `TDCSG.CriticalRadius.ProjectionHeight`.
The disks are centred at $-1,1$. Let $N=\operatorname{lcm}(m,n)$,
$q=\exp(-2\pi i/N)$, $K=\mathbb Q(q)$ and $d=\varphi(N)/2$.

## Which finite radii converge to the first radius?

For admissible orders and one common closed radius, let $R_k$ be the
least radius at which some seed reaches at least $k+2$ distinct affine
maps $z\mapsto uz+b$ by active forward turns. Different maps may send
the seed to the same point. The [threshold theorem](../../TDCSG/CriticalRadius/ProjectionHeightThreshold.lean)
proves attainment, monotonicity, algebraicity and
$$
 R_k^2\in K,\qquad \sup_k R_k=\operatorname{firstRadius}(m,n).
$$

* [Paths](../../TDCSG/CriticalRadius/ProjectionHeightPaths.lean) use a test
  at $(c-b)/u$ before turning about $c$. Enclosing the tests in a disk
  about a new seed replays every step. Evaluating all frames recovers
  the whole orbit. Inactive steps fix the point and a forward rotation
  has finite order, so it suffices to close the set under forward turns.
* Start with the identity. To add a missing frame, follow a path to it
  until the first edge leaving the stored family. Use the stored path
  to the predecessor. After $k+1$ additions there are at most $k+1$
  tests at prefix depths at most $k$. In every embedding the slopes
  have norm one and a turn adds at most two to the translation bound.
  Thus the test centres are cyclotomic integers of bound $2k+1$.
* The field norm separates distinct integers at fixed conjugate bound,
  so only finitely many lie there (`finite_cyclotomicSize`). Only finitely
  many subsets can supply these tests. Each nonempty subset admits a
  minimum enclosing disk by compact minimization, so the allowed radii
  form a finite union of closed rays. At the minimum, the two or three
  contact criterion puts the centre and squared radius in $K$, also
  covering radius zero separately.
* At the first radius an infinite orbit gives arbitrarily many frames.
  Below it the group is finite. Each endpoint has at most $N$ possible
  slopes, giving a uniform bound on frame counts there. This proves
  `firstRadius_eq_iSup_threshold`.

A monotone supremum of algebraic numbers can be transcendental. The
[mixed frame gap](critical-mixed-frame-gap.md) puts each finite threshold
strictly below the limit, with an explicit inverse-power bound in the
frame index. Extending the [equal-order quotient bounds](critical-depth-height.md)
to mixed orders remains open. These estimates leave algebraicity of
the first radius at seven undecided.

## One calibrated coordinate

For $N\ge3$ supply $p\in\mathbb N$ with $\sqrt p\notin K$. For the
difference $z$ of two candidates put
$$
 A=z+\bar z,\quad B=(q-\bar q)(z-\bar z),\quad
 X=A+\sqrt p B,\quad Y=A-\sqrt p B.
$$
Then $X/2=x_t(z)=\Re z+t\Im z$ at $t=-2\sqrt p\,\Im q$.
For nonzero $z\in K$ neither factor vanishes. Indeed $A,B$ lie in
$K$ and their simultaneous vanishing forces $z=0$. This proves
injectivity on the whole field (`injOn_coord`).

For a cyclotomic integer $z$ with conjugates bounded by $H$ and
physical norm bounded by $D$, the [product proof](../../TDCSG/CriticalRadius/ProjectionHeightBasic.lean)
uses $XY=A^2-pB^2$ in $K$. Each conjugate has modulus at most
$(4+16p)H^2$, and $|Y|\le(2+4\sqrt p)D$. The field norm keeps both
physical conjugates. For distinct candidates this yields
$$
 1\le |x_t(z)|\,
 \underbrace{2(2+4\sqrt p)D\,((4+16p)H^2)^{d-1}}_{\text{scale}}.
$$
An error strictly less than $1/(2\,\text{scale})$ gives a unique match
against an exact candidate list if a match exists (`decode`).

| Application | $H$ | $D$ |
| --- | --- | --- |
| Two centres of one short minimum support (`separated_support`) | $4k+2$ | $2\operatorname{firstRadius}(m,n)$ |
| Two signed words of length at most $L$ from zero (`word_separation`) | $4L$ | $2(1+\max(r,s))$ |

The second row uses the same pair of disk radii for both words.
The left radius $r$ may differ from the right radius $s$, and
inactive letters count toward $L$. At fixed radii the gap has lower bound of order
$L^{-2(d-1)}$. For $N=5,10$ take $p=2$. If $\sqrt2$ were in $K$, it
would lie in the twentieth cyclotomic field. For a primitive eighth
root $u$, that field contains $u^2$ and $(1+u^2)^2=2u^2$ would put
$u$ there too. This would force a field of degree eight to contain
the fortieth cyclotomic field of degree sixteen (`sqrt_two_notMem`).

At order ten [strip recovery](tensor-strip-recovery.md) locates the
visible marks of an injective earlier-core sample in the unrestricted
affine universe of zero (`locate_ten`). With physical words from zero of
length at most $L\ge1$ and common radius $r$, detected coordinates
are separated by at least
$1/(4608(1+2\sqrt2)(1+r)L^2)$ (`scan_gap_ten`). The estimate assumes
exact ranks, including probes with singleton intervals. It locates members
of strict components that contain another sample mark. The gap does
not certify robustness to rank errors.

Build and test with `lake build TDCSG.CriticalRadius.ProjectionHeightExamples`.
The [examples](../../TDCSG/CriticalRadius/ProjectionHeightExamples.lean)
include a mixed support above radius one, a right inverse inactive at
radius zero followed by a left rim turn at radius one, and both visible
marks of a tenfold scan at zero and its first left image.

[Independent review](referee-report-phase-code-projections.md)
