# Large orders separate the overlap from the union

Eric Vergo and OpenAI GPT-6.3 Astra

Let $k=\min(m,n)$ and place the disk centres at $-1$ and $1$. Denote the first
radius with an infinite orbit by $F$, the infimum for universal infinitude on the
closed overlap by $U$, and the corresponding infimum on the closed union by $T$.
For **every pair with $k\ge111$**, Lean proves

$$
1<F\le U\le 1+\frac{110}{k}<2=T.
$$

The following conclusions already hold for $k\ge110$. Every overlap seed has
infinite orbit for **all** $r\ge1+110/k$. All closed-union orbits are dense at
$r=2$ itself. For any positive radius and any of the three seed domains, the
existence of one dense orbit and the density of every orbit are both equivalent
to $r\ge2$. Density here always concerns the full closed union.

For example, take $(m,n)=(220,221)$ and $r=3/2$. The sufficient bound holds
with equality. Every orbit from the overlap is infinite, yet each centre stays
fixed and no orbit is dense in the full union.

In [LargeOverlap.lean](../../TDCSG/Supercritical/LargeOverlap.lean),
`large_order_thresholds` gives the displayed comparison,
`allInfinite_overlap_of_large_orders` gives the sufficient range and
`density_iff_of_large_orders` includes the density endpoint.
`eventually_allInfinite_overlap` works for every fixed $r>1$.
`tendsto_overlapSuperRadius` and `tendsto_firstRadius` give $U,F\to1$ as
both orders tend to infinity independently. No divisibility relation is required.
The sufficient bound need not be optimal. Whether the overlap property holds
throughout $[U,1+110/k)$ remains a separate question.

## From the overlap to a central ball

Suppose $1+7/k\le r\le2$. For an overlap seed $p$, select a centre $c$ at
distance $a\ge1$ from $p$. The other centre is $d=-c$. Along the unit semicircle
about $d$ from $0$ to $2d$, the distance to $c$ runs from one to three.
Since $a\le2$, some point $y$ on this semicircle satisfies

$$
|y-c|=a,\qquad |y-d|=1.
$$

A power of the turn about $c$ takes $p$ to a point $x$ within $a\pi/k$ of $y$.
Indeed, the residual angle is at most $\pi/k$, and a chord is at most its arc
length. The first turn is active because $a\le r$. The second is active because

$$
|x-d|\le1+2\pi/k\le r.
$$

Choose a power about $d$ taking $y$ within $\pi/k$ of zero. The same power
applied to $x$ ends at a point $z$ with $|z|\le3\pi/k<10/k$, since the
rotation preserves the distance between $x$ and $y$. The proof works in either
order of the centres and allows a contact on either rim.
See [orbit_meets_central_ball](../../TDCSG/Supercritical/LargeOverlapGeometry.lean).

## The margin for infinitude

[LargeLocal.lean](../../TDCSG/Supercritical/LargeLocal.lean) shows that for
$m,n\ge7$ the orbit of every seed satisfying $|z|+1+100/k<r$ approximates
the entire open ball given by this inequality. In particular its orbit is
infinite. The local construction uses the displacement between the two possible
orders of applying the turns. If $u=e^{-2\pi i/m}$ and $v=e^{-2\pi i/n}$,
this displacement is $w=2(1-u)(1-v)$. The four shifts $u^jw$, $0\le j\le3$,
and their negatives realize an irrational rotation modulo one on each of two
short segments. The identity

$$
(2\cos(2\pi/m)-1)u=1+u^2-u
$$

gives the irrational increment. The segment directions $uw$ and $u^2w$ are
independent over $\mathbb R$. The resulting neighbourhoods in an orbit closure
and the connectedness of the open ball give the claim.

For $1+110/k\le r\le2$, the two turns above bring every overlap seed into this
open ball. The strict inequality $3\pi<10$ ensures a positive margin even at
the lower endpoint. At $r>2$, universal density follows from the radius-two
result below by monotonicity on the union. This avoids assuming that a property
of every seed persists as new seeds enter the overlap.

## Density at radius two

At $r=2$ every closed-union orbit reaches the closed overlap, including orbits
from the centres. Hence each orbit reaches $|z|<10/k$, and its closure
contains this entire ball by local density.

For the reverse inclusion needed for density, consider a target in the open
union other than a centre. If it lies at distance $0<a<2$ from an active
centre, turn it towards the opposite centre. The squared distance to the
opposite centre after a nearest power is at most $4-2a+a^2<4$. The target
therefore reaches the **open** overlap. Choose a radius $s<2$ covering the
first turn and both distances of the point reached, with $s\ge1+7/k$.
Apply the two-turn reduction at $s$. The entire path now uses moves strictly
inside the radius-two disks. Such paths reverse on the radius-two orbit
closure by [orbit_subset_closure_of_lt](../../TDCSG/Supercritical/Descent.lean).
The target belongs to that closure. The remaining targets follow by closedness,
since the open union minus the two centres is dense in the closed union.
See [allDense_two_of_central_ball](../../TDCSG/Supercritical/LargeOverlapTransfer.lean).

## Further questions

These ideas go beyond the formal results above.

1. **Describe the orbit closures below two.** Let $K(r)$ be the union of the
   images of the closed overlap under all powers of each single turn. This is a
   finite union of compact sets. Away from the overlap only one turn can act,
   so orbits outside $K(r)$ should be finite. For $1+110/k<r\le2$, reverse
   strict paths from the open overlap and pass to its closure. Applying each
   single turn to open-overlap targets before taking the closure should give
   density in all of $K(r)$ for every seed there.

2. **Try for an upper bound of order $k^{-2}$.** Put $H=r^2-1$. The intermediate
   point satisfies $|y|^2=(a^2-1)/2\le H/2$. A first angular error $\alpha$
   changes the squared distance to the opposite centre by at most
   $2a\alpha^2+4|\operatorname{Im}y|\,|\alpha|$, by expanding the rotation.
   This is small compared with $H$ if $k\sqrt H$ is large. Aim the second turn
   from the actual point towards zero. The remaining imaginary part is of order
   $1/k$ and the real part should be small compared with $H$. Track these two
   coordinates separately through every prefix of the bounded words realizing
   the shifts. Each shift itself has size of order at most $k^{-2}$. The goal is
   to fit these paths inside the thin overlap when $r-1\ge C/k^2$.

3. **Seek matching lower bounds using axial seeds.** Suppose $7\le m=k\le n$
   and $1<r<\sec(2\pi/k)$. The point $x=r-1$ is on the left rim.
   Its circle about the right centre touches the left disk only at $x$.
   A distinct image under a left power could return to the overlap only if
   $r\cos(2\pi/k)\ge1$. Thus its two finite cycles should have no further
   overlap contact. For a stronger candidate write $c_j=\cos(2\pi/j)$ and
   balance the two nearest return distances from an axial seed,
   $f_m(x)^2=(1-x)^2+4(1+x)(1-c_m)$ and $f_n(-x)^2$.
   The balancing point is $x=(c_n-c_m)/(c_m+c_n-1)$. Check the case
   $r<1+|x|$ separately using the rim construction. At equal orders the
   axial bound is $\sqrt{5-4c_m}$. For that case a stronger candidate comes
   from the [two-polygon orbit](../../TDCSG/Supercritical/Necklace.lean).
   Its finite range begins at $\sec(\pi/m)$, so the rim construction should
   cover the smaller radii as well.
