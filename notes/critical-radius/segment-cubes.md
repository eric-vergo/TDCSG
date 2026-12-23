# Segments and uniformly wide split cubes

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

Fix a matching order $n$ and a radius $R$. Write $X_R$ for the seeds whose
orbits at $R$ are infinite. A [split cube](../../TDCSG/Family/SplitCube.lean)
has seed $p$, sides $v,w$, displacement $d$ and width $|v|+|w|$. A word
bound $M$ limits the number of words on each starting face. It places
no bound on the lengths of those words.

The following conditions are equivalent.

1. There is an $\varepsilon>0$ such that for every $r>R$ some split cube
   at $r$ has width at least $\varepsilon$ and finitely many words per
   face. The word count may depend on $r$.
2. $X_R$ contains a nondegenerate closed straight segment.
3. There is an $L>0$ such that for every $r>R$ and every $\eta>0$ some
   split cube at $r$ has $|v|\ge L$, $|w|+|d|<\eta$ and at most
   $k=\lfloor(R+1)/(r-R)\rfloor+1$ words per face. The bound $k$
   is independent of $\eta$.

Both equivalences are formalized in [SegmentCubes](../../TDCSG/Family/SegmentCubes.lean)
as `hasSplitCube_forall_gt_iff_exists_infinite_orbit_segment` and
`hasThinSplitCubes_mesh_iff_exists_infinite_orbit_segment`. They apply
in particular at $R=r_c(n)$. The length $L$ can differ from the original
width bound $\varepsilon$.

For $1\Rightarrow 2$, every point on the
[longer base edge](../../TDCSG/Family/SplitCubeSegment.lean) has an infinite
orbit. [Compactness](../../TDCSG/CriticalRadius/SegmentAttainment.lean)
gives a limiting segment at $R$ of length at least $\varepsilon/2$.
Condition 3 implies 1 immediately. The rest of the construction proves
$2\Rightarrow 3$.

## Dense endpoints of one rotation factor

A reachable frame at $x$ acts by $z\mapsto\alpha(z-x)+y$, where a word
valid at $x$ reaches the endpoint $y$. Write $E_{s,x,\alpha}$ for these
[endpoints](../../TDCSG/Family/FrameEndpoints.lean) at radius $s$. Two
reachable frames with the same rotation factor $\alpha$ and endpoints
$b,c$ witness the [frame shift](../../TDCSG/CriticalRadius/FrameTile.lean)
$\alpha^{-1}(c-b)$ at $x$. Call a pair of shifts independent when it
spans the real plane.

Let $I\subseteq X_R$ be a nondegenerate segment. Its existence forces
$n>0$. There are two cases.

### A seed with only one direction at small scales

Suppose some $x\in I$ lacks arbitrarily small independent pairs.
There are [arbitrarily small nonzero shifts](../../TDCSG/CriticalRadius/FrameTileConverse.lean)
at every infinite seed. Fixing one of these below half the failing scale
gives a unit vector $V$ and $\delta>0$ such that all shifts at $x$ of
length below $\delta$ lie in $\mathbb R V$.

Take an [infinite-range normalized switch walk](../../TDCSG/CriticalRadius/SwitchWalk.lean)
with pulled-back centers $a_i$ and physical centers $c_i$. It starts at
$a_0=c_0$. The [reachable translation](../../TDCSG/CriticalRadius/SmallFrameRank.lean)
at each step is $z\mapsto z+c_i-a_i$. Indeed the two successive rotations
have factors $\zeta^k$ and $\zeta^{-k}$, where $\zeta=\exp(-2\pi i/n)$.
The equation $\zeta^k(a_{i+1}-a_i)=c_{i+1}-c_i$ gives the next translation,
and $|x-a_i|,|x-a_{i+1}|\le R$ make the two turns valid.

Cover the closed disk about $x$ of radius $R$ by finitely many open balls
of radius $\delta/2$. If $a_i,a_j$ share a ball and $c_i=c_j$, their
difference is a frame shift shorter than $\delta$. Thus the $a_i$ have
only finitely many heights perpendicular to $V$.

The [parallel slices](../../TDCSG/CriticalRadius/ParallelSlices.lean) give
an interval system with an infinite connected component. Each step in
that component, in either direction, realizes a reachable translation
by the same switch calculation. On one slice the component is dense in
an open interval. The affine map from its slice coordinate to the endpoint
is injective. Restricting the approximating points to this interval
before taking the closure gives a nondegenerate closed segment $J$ with

$$
 J\subseteq\overline{E_{R,x,1}\cap J}.
$$

The [line argument](../../TDCSG/Family/SegmentLine.lean) thus gives
approximating endpoints on the exact segment, including approximations
to its two ends. It uses just the one infinite seed $x$.

### Independent small shifts everywhere

Suppose every seed in $I$ admits arbitrarily small independent pairs.
Choose $R<S<r$, put $\Delta=S-R$, fix $x_0\in I$ and let
$E=E_{S,x_0,1}$. The [tube theorem](../../TDCSG/Family/SegmentTube.lean)
shows that $B(x,\Delta)\subseteq\overline E$ for all $x\in I$. The
same proof works for any connected set of seeds with this property.

First let $x\in I\cap\overline E$ and $|y-x|<\Delta$. Given any
tolerance, take $a\in E$ close to $x$ and independent shifts $u,v$ at
$x$ so that $m=|u|+|v|$ is below the tolerance and

$$
 |a-x|+|y-a|+2m\le\Delta.
$$

Write $y-a=Au+Bv$ for real $A,B$. For each integer pair $(i,j)$,
consider the open set of parameters $t$ satisfying
$|tA-i|<1$ and $|tB-j|<1$. These sets cover $[0,1]$ by rounding.
Call the pair reachable if $b=a+iu+jv\in E$.

If two sets overlap at $t\in[0,1]$, their integer indices differ by at
most one in each coordinate. For the first pair,
$|b-x|\le |a-x|+|y-a|+m$. If it is reachable, we can move to the second
pair by at most one step along each of $u,v$, taking either sign.
The [margin lemma](../../TDCSG/Family/WordCubeThreshold.lean) realizes each
step $h$ from its starting point $q$ by a valid translation word at $S$,
because $|q-x|+|h|\le\Delta$. Concatenation preserves reachability.

The unions of the open sets for reachable and unreachable pairs are
therefore disjoint on $[0,1]$. The pair $(0,0)$ is reachable. Connectedness
gives a reachable pair at $t=1$, whose endpoint is within $m$ of $y$.
Thus $y\in\overline E$. The set $I\cap\overline E$ is relatively open
and closed in $I$ and contains $x_0$, proving the tube theorem.

## From dense endpoints to arbitrarily thin cubes

Use the endpoint set $E=E_{s,x,\alpha}$ with $s=R$ in the line case
and $s=S$ in the tube case. For $h=c-b$ with $b,c\in E$ and $|h|<r-s$,
the translation by $h$ has a [finite word cover](../../TDCSG/Family/SegmentCover.lean)
at $r$ on every compact subset of $\overline E$.

Indeed, starting at $a\in E$, undo its reaching word and follow the word
for $c$. This translates by $c-a$ at $s$. Undoing the word for $b$ and
following the word for $a$ translates by $a-b$ at $b$. At $c=b+h$ this
second word remains valid at $s+|h|$ by
[perturbation](../../TDCSG/Family/RepeatWord.lean). The concatenation
translates by $h$ and works at $r$ on the ball about $a$ of radius
$r-s-|h|$. Compactness gives finitely many such words.

All endpoint differences are algebraic integers, since the common linear
part cancels and every letter has an algebraic integer rotation factor
and center. For fixed independent algebraic integers $v,w$, the
[displacement bound](../../TDCSG/CriticalRadius/FrameTileConverse.lean)
excludes $kd\in\mathbb Z v+\mathbb Z w$ for every integer $k>0$ and
every sufficiently small nonzero algebraic integer $d$. To see this,
write the real coordinates of $d$ as determinant ratios with denominator
$D=2\operatorname{Im}(\overline v w)$. The doubled determinants are
algebraic integers. Choose a nonzero integer $m$ making $m/D$ integral.
If both coordinates were rational, their multiples by $m$ would be
rational algebraic integers, hence integers. For small $d$ both would
have absolute value below one, forcing $d=0$. For one vector $v\ne0$,
apply the same bound to $v,iv$.

In the [line case](../../TDCSG/Family/SegmentLineChord.lean), write
$J=[p,q]$ and choose a short forward difference $h=t(q-p)$ with
$0<t<1/4$ and $|h|<r-R$. Choose $N=\lceil 1/(2t)\rceil$.
Then $v=Nh$ covers between one half and three quarters of the segment.
Set $w=0$ and choose a still shorter forward difference $d$ satisfying
the displacement bound and $|d|<\min(\eta,|q-p|/4,r-R)$. The whole
parallelogram spanned by $v,d$ stays in $J$.

In the [tube case](../../TDCSG/Family/SegmentCoverPlane.lean), write
$I=[p,q]$. Choose a compact closed neighborhood of $I$ inside
$\overline E$. For sufficiently large $N$ the difference set $E-E$
contains $h$ with $|h|<r-S$ and $v=Nh$ as close to $q-p$ as desired.
The difference set is dense in a neighborhood of zero. Choose a short
$w\in E-E$ off the line of $v$, then a sufficiently short
$d\in E-E$ inside the open parallelogram spanned by $v,w$. This
ensures $|w|+|d|<\eta$, the displacement bound, and containment of
the entire cube in the chosen neighborhood.

In both cases the compact region gives finite covers for $h,w,d$.
[Repeating the cover](../../TDCSG/Family/SegmentCoverScale.lean) for $h$
a total of $N$ times gives the translation by $v$ on its starting
face. Each intermediate point has coefficient $j/N$ along $v$ and
stays in the region. The zero shift uses the empty word. This gives
$|v|\ge L$ where $L$ is a quarter of the length of $J$ or $I$,
respectively. That segment was fixed at $R$, independently of $r,\eta$.

## The word count

Fix $r>R$ and choose $k$ as in condition 3, so $R+1<k(r-R)$.
Choose $s>R$ sufficiently close to $R$ that $(s+1)/k<r-s$. Construct
a cube at $s$ with the same length bound $L$ and with $|w|+|d|$
below both $\eta$ and $r-s-(s+1)/k$.

Both ends of the long edge belong to the disk union at $s$, since they
admit a nonzero translation by $d$. Hence $|v|\le 2(s+1)$. Divide
that edge into $k$ equal intervals. For each long face take one word
at each interval midpoint. The distance from any point on the face to
one sample is at most

$$
 |v|/(2k)+|w|+|d|\le r-s.
$$

The sampled word therefore works at $r$. The short face needs only one
word, since its diameter is at most $|w|+|d|$. This proves condition 3
by a [single row of samples](../../TDCSG/Family/SplitCubeMesh.lean).
The [thin cube bound](../../TDCSG/Family/SegmentMesh.lean) holds for
any positive integer $k$ satisfying $R+1<k(r-R)$.

## When there is no segment

If $X_R$ contains no nondegenerate segment, for every $L>0$ some
$s>R$ excludes split cubes of width at least $L$ at every radius
$r\le s$, uniformly over **all** finite word counts. Otherwise
condition 1 would hold by monotonicity in the radius.

Every infinite seed at $R$ then has arbitrarily small independent shift
pairs. A failure at even one seed would give the line construction and
hence condition 1. The tube theorem therefore applies to every connected
subset of $X_R$. All three consequences are proved in
[SegmentCubes](../../TDCSG/Family/SegmentCubes.lean).

## Fixed word counts at the critical radius

Suppose some radius gives an infinite group and set $R=r_c(n)$.
There are two distinct tests.

* **Ordinary split cubes.** A common positive width at every $r>R$
  with one fixed word bound $M$ implies that $R$ is
  [algebraic](../../TDCSG/Family/SplitCubeThreshold.lean). If $R$ is
  transcendental and $X_R$ contains a segment, condition 3 still gives
  a common positive length. Every fixed word bound eventually fails
  for that width as $r$ decreases to $R$.
* **Arbitrarily thin split cubes.** Fix $M>0$ and a single radius $r$.
  There exists an $L>0$ such that every $\eta>0$ admits a cube with
  $|v|\ge L$ and $|w|+|d|<\eta$ using at most $M$ words per face
  exactly when $r>R$. The [criterion](../../TDCSG/Family/ThinCubeThreshold.lean)
  holds even for $M=1$.

For the second test, [centering a thin cube](../../TDCSG/Family/ThinCubeAbove.lean)
at an infinite seed at $R$ works for any $0<L<2(r-R)$ with one word
per face. Conversely, [midpoint contraction](../../TDCSG/Family/ThinCubeBound.lean)
gives

$$
 L\le 2M\sqrt{r^2-R^2}.
$$

This upper bound only requires $d$ to be arbitrarily small. It excludes
fixed $L>0$ and fixed $M$ near $R$ for every order, including orders
with algebraic critical radius. The [directional refinement](thin-cube-directions.md)
considers the extra restriction imposed by the direction of the long edge.
