# Universal infinitude persists on the overlap

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Use two closed disks of common radius $r$, with centers $-1$ and $1$
and rotation orders $m,n$. An admissible pair has $m,n\ge3$ and least
common multiple five or at least seven. Let $U$ be the infimum of the
positive radii at which every seed in the closed overlap has an
infinite orbit. Let $T$ be the corresponding infimum on the closed union.

For each admissible pair, the radii giving universal infinitude on
the overlap are exactly $[U,\infty)$, and

$$
T=\max(2,U).
$$

If $k=\min(m,n)\le6$, then $U=T$. If $k\ge7$, the axial construction
gives $U\ge1/\cos(2\pi/k)$.
[Threshold theorems](../../TDCSG/Supercritical/OverlapMono.lean)

## The axial obstruction below two

Suppose $1<s<2$. Take the seed $p=-1+s$ on the left rim. The
circle about the right center through $p$ has radius $2-s$. This
circle meets the left disk only at $p$, since the two radii add
to the distance between the centers. After any nonidentity left
power with multiplier $u$, the squared distance to the right center
is

$$
s^2+4-4s\operatorname{Re}(u).
$$

The adjacent $m$th roots of unity have largest real part among
nonidentity powers. If $s\cos(2\pi/m)<1$, only $p$ in the left
rotation cycle belongs to the right disk. Thus the two finite
rotation cycles through $p$ are together invariant under both turns.
The right-rim seed gives the reflected obstruction with order $n$.
Universal infinitude on the overlap requires
$s\cos(2\pi/m)\ge1$ and $s\cos(2\pi/n)\ge1$. Both cosines of
the half-step angles are at least the corresponding full-step cosines.
[Axial finite orbits](../../TDCSG/Supercritical/OverlapAxial.lean)

## Reaching the old overlap within the extra radius

Suppose all overlap seeds at radius $s$ have infinite orbit and
$1<s<2$. Increase the common radius to $r\ge s$, write
$\delta=r-s$, and take any seed $p$ in the enlarged overlap. Let
$d=|p+1|$.

* If $d\le s-\delta$, project $p$ into the old right disk of radius
  $s$. This takes distance at most $\delta$, since $p$ is in the
  right disk of radius $r$. The resulting point also belongs to the
  old left disk by the triangle inequality.
* If $d>s-\delta$, then $|d-s|\le\delta$ because $d\le r$.
  Rescale $p$ radially about the left center onto the radius-$s$ rim.
  If $p$ is the center, choose any ray. A nearest left power turns
  the rescaled point toward the other center. Its distance squared
  to the right center is at most $s^2+4-4s\cos(\pi/m)\le s^2$
  by the angular bound. Thus it lands in the old overlap. Apply
  that same power to $p$ at radius $r$, where the turn is legal.
  The two resulting points remain within $\delta$ of each other
  because the common rotation is an isometry.

In both cases the orbit of $p$ reaches a point within $\delta$ of
an old overlap seed.
[Proximity lemma](../../TDCSG/Supercritical/OverlapMono.lean)

## Replaying mixed-order words

For any orbit endpoint at the smaller radius, replay a path on
every perturbed seed within the radius increase, omitting letters
that act outside their disks on the original path. An acted-on
point lies within the old closed disk and the replayed point differs
by at most the radius increase. Thus the replay uses the correct
affine turn even at equality. The offset is rotated by the product
of the retained linear factors, a root of unity of order dividing
$\operatorname{lcm}(m,n)$. The perturbed endpoint therefore determines
the old endpoint up to finitely many possible offsets. If the old
orbit is infinite, the perturbed orbit is infinite.
[Transport](../../TDCSG/Supercritical/LocalShifts.lean) ·
[Infinitude transfer](../../TDCSG/Supercritical/OverlapReplay.lean)

Apply this to the two nearby points from the preceding construction.
This proves persistence from $s<2$. For $s\ge2$, universal infinitude
on the overlap is equivalent to universal infinitude on the union.
At these radii monotonicity on the union follows by descent from the
larger disks to the smaller union.
[Overlap and union domains](../../TDCSG/Supercritical/Domains.lean) ·
[Descent](../../TDCSG/Supercritical/Descent.lean)

## Consequences for both thresholds

The overlap infimum is attained by closedness, so persistence gives
the full ray. The union threshold is at least two since below two
each disk center is fixed. At and above two the overlap and union
conditions agree, giving the maximum formula.

For $3\le k\le6$, the cosine of the full step is at most $1/2$.
The axial condition prevents overlap infinitude below two, so $U=T$.
For $k\ge7$, the full-step cosine exceeds $1/2$. If $U<2$, the axial
condition at $U$ gives the secant lower bound. If $U\ge2$, the
secant is itself below two.
[Final statements](../../TDCSG/Supercritical/OverlapMono.lean)
