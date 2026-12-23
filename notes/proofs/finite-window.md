# An algebraic window when one disk radius is free

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the centers at $-1,1$ and let $h,r$ be the respective radii. Hearn
et al. describe the unequal-radius family and ask whether critical radii
are algebraic in [*Two-Disk Compound Symmetry Groups*, pp. 30, 33, 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf).
We optimize over $r$ and ask for the least $h$ permitting an infinite orbit.

Let $m,n\ge2$, $L=\operatorname{lcm}(m,n)\notin\{1,2,3,4,6\}$ and
$K=\mathbb Q(e^{-2\pi i/L})$. Write $H$ for this optimal left radius.
The theorems in [FiniteWindow](../../TDCSG/CriticalRadius/FiniteWindow.lean)
prove that $H$ is attained at $r=H+2$. There is an explicit sequence of
finite tests giving nondecreasing algebraic numbers $A_k$ with

$$
 A_k^2\in K,\qquad A_k<H,\qquad \lim_{k\to\infty} A_k=H.
$$

For $m=2$ and admissible $(n,n)$ put $B=n(1+32n^2)$ and
$E=A_{L(B-1)}$. Then

$$
 2\sin(2\pi/n)<E<H.
$$

For **all** $h\le E$ and all right radii the group is finite. For
$h<E$ every orbit has at most $LB$ sites. The explicit count is for
the open window. At equality a uniform bound follows from $E<H$.

## What the finite test counts

Allow the right rotation everywhere. Starting from the identity,
store each reachable affine map $z\mapsto uz+b$ as a frame $(u,b)$.
A left step about $c=-1$ is legal from seed $x$ when
$|(c-b)/u-x|\le h$. Right steps require no test. All slopes satisfy
$u^L=1$. Thus each site has at most $L$ frames over it, since the
slope and the site determine the offset.

Inside the disk of radius $h+2$ about $1$, both moves preserve that
disk and the free motion agrees with the original orbit at $r=h+2$.
Outside, all accessible frames fix $1$ and there are at most $L$ of
them. Any other right radius gives a subset of the free motion.
Consequently even for a prescribed seed an infinite orbit for some $r$
is equivalent to one at $h+2$.
[FiniteWindowPaths](../../TDCSG/CriticalRadius/FiniteWindowPaths.lean)
proves `sites_eq_orbit`, `encard_frames_le` and `infinite_orbit_iff`.

For $d=L+k$, let $A_k$ be the least $h$ for which some seed reaches
$d+1$ distinct frames. One can stop a connected exploration after
$d$ additions. Whenever a missing frame is reachable, take the first
edge out of the stored family along a path to that frame. Use the
already stored path to its predecessor. This gives $d+1$ frames with
paths of length at most $d$, sharing at most $d$ left tests. Each
pulled-back center is a cyclotomic integer whose conjugates have
modulus at most $2d-1$. Indeed, the offset grows by at most two per
step in every embedding, and the last test precedes its step.
[FiniteWindowSupports](../../TDCSG/CriticalRadius/FiniteWindowSupports.lean)
proves `short_support`, `count_iff` and `finite_supports`.

There are finitely many such test sets by the
[conjugate bound](critical-projection-height.md). Equivalently, for a
finite search one can list all paths of length at most $d$ and take
unions of their left tests for families with $d+1$ different endpoints
in frame space. For each family minimize the radius of a disk covering
its tests. A family using no left turn has at most $L$ frames.
Every feasible radius set is a closed ray, and a common radius giving
an infinite orbit supplies all frame counts. The minimum exists. At
any minimizing seed the [contact theorem](../../TDCSG/CriticalRadius/ThresholdContacts.lean)
puts both that seed and the squared radius in $K$.
[FiniteWindowThreshold](../../TDCSG/CriticalRadius/FiniteWindowThreshold.lean)
gives `threshold_support`, `mem_field` and `isAlgebraic_threshold`.

## Why the limit works and every finite stage falls short

At $h=\sup_k A_k$ the seed sets for successive frame counts are
nonempty, nested and closed. Each is a finite union of intersections
of closed disks. They lie inside the common compact right disk.
A seed in their intersection has infinitely many frames, hence
infinitely many sites. Conversely, any infinite orbit gives every
frame count. Below the limit some finite count fails, uniformly
over seeds and right radii. The uniform orbit bound gives a finite
group. This proves `isLeast_limit`, `exists_infinite_orbit`,
`works_iff`, `group_iff` and `uniform_bound`.

An orbit meets any circle in only finitely many sites. For each of the
$L$ possible slopes the offsets lie on a translated circle and are
cyclotomic integers, so the [circle theorem](../../TDCSG/CriticalRadius/OrbitSphere.lean)
applies. In an infinite orbit consider the seed and all visits to the
left rim. Every finite path can be continued from one of these finitely
many starting points using only strict left tests, by taking the suffix
after its last left rim turn. At least one starting point must therefore
reach infinitely many sites with strict left tests and free right turns.
At every finite count the maximum distance for a short support there
is strictly less than the working radius. Apply this at $H$ to obtain
$A_k<H$ for all $k$.
[FiniteWindowStrict](../../TDCSG/CriticalRadius/FiniteWindowStrict.lean)
proves `finite_inter_sphere`, `strict_from_orbit`, `works_iff_strict`,
`threshold_lt_limit` and `tendsto_threshold`.

## The half turn and checks

The [second-chord theorem](half-window.md) bounds all orbits by $B$
through $2\sin(2\pi/n)$. Thus at most $LB$ frames occur per seed there.
The attained stage requiring $LB+1$ frames must cost strictly more.
This proves `second_chord_lt_endpoint`. The strict gap to $H$ gives
`finite_window`. For $F=\operatorname{firstRadius}(n,n)$,
containment and the [half-turn lift](../../TDCSG/Tensor/CapacitySynthesisMixed.lean)
give the complementary comparison `half_bounds`,

$$
 2F-2\le H\le 2\sqrt{F^2-1}.
$$

The [public checks](../../scripts/critical-radius/FiniteWindow.lean) verify the sevenfold
index $153748$ and the open bound $153762$, show $H>2$ at five, test
$(3,5)$ and exclude $(2,6)$. A collision at zero left radius illustrates
why frame and site counts differ. The 28 named results and six probes
report only `propext`, `Classical.choice` and `Quot.sound`.

The finite tests define the endpoints exactly. No numerical enumeration
of the sevenfold minimum was carried out. The algebraicity of $H$
remains open. Strictness excludes recovering $H$ from any one of these
counts. A next test is to bound the gap $H-A_k$ in terms of $k$ by
tracking the conjugates of nearby rim tests.
