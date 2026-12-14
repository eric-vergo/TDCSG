# Counting orbits of radial rotations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take centres $0,1$ and signed turn fractions $f,g$. The twist around
$c$ sends $z$ to $c+u(z-c)$ with $u=\exp(2\pi i f(|z-c|))$, using
$g$ at the other centre. Suppose both fractions have absolute value in
$(0,1/2)$ at every positive radius. The values at zero are unrestricted.
If $r|f(r)|\to0$ as $r\to\infty$, every forward orbit has infinitely
many points in some bounded ball. The conclusion also holds for every
nonempty forward-invariant set.

The [action](../../TDCSG/Smoothing/Basic.lean) uses finite words in the
two forward generators, including the empty word. Each generator
preserves its own radius. Negating its fraction gives its inverse.
The [decay theorem](../../TDCSG/Smoothing/Tails.lean)
`not_finiteOnBalls_forwardOrbit` needs neither continuity nor monotonicity.

## Two vanishing harmonics

Fix a finite set $A$ mapped into itself by the twist at $c$. The twist
is injective, so permutes $A$. Write $x=(z-c)v$ for a fixed complex
number $v$ and $r=|z-c|$. For $k=1,2$ and any complex weight $w(r)$,
the sum of $w(r)x^k$ over $A$ is zero.

Indeed, away from $c$ we have $u^k\ne1$. The difference between
$w(r)x^k/(1-u^k)$ at a point and at its image is $w(r)x^k$. At $c$
both terms can be set to zero. The differences sum to zero by the
permutation. This is `sum_radial_mul_pow_eq_zero` in
[Moments](../../TDCSG/Smoothing/Moments.lean).

For the opposite centre $d$, put $v=(d-c)^{-1}$. Then $|x|=r$ and
$s=|z-d|=|x-1|$. The identities

$$
s^2-r^2=1-2\Re x,\qquad
s^4-r^4=1+4r^2+2\Re(x^2)-4(1+r^2)\Re x
$$

give $\sum(s^2-r^2)=|A|$ and $\sum(s^4-r^4)=|A|+4\sum r^2$
by the vanishing harmonics. See `twist_moments`. A finite set invariant
under both turns would give the first sum with opposite signs, hence
has to be empty (`Forward.infinite`).

## Pairs crossing a radius

Suppose a forward-invariant set $S$ meets every closed ball in only
finitely many points. Count the pairs $(z,c)$ with $z\in S$ and
$r=|z-c|\le R$. Write $N(R)$ for their number and $M(R)$ for their
sum of $R^2-r^2$. The truncation at either centre is invariant under
its own twist, so we can add the two moment identities. When both
radii are at most $R$, the two contributions of the same point cancel.
For $R\ge1$ each remaining pair has $R-1<r\le R<s\le R+1$. Thus

$$
R^2+(R-1)^2\le \frac{s^4-r^4}{s^2-r^2}\le R^2+(R+1)^2.
$$

Multiply by $s^2-r^2$ and sum. The fourth moment difference is
$(1+4R^2)N(R)-4M(R)$ and the second is $N(R)$. Rearranging gives
`FiniteOnBalls.deficit_bounds`,

$$
R(R-1)N(R)\le2M(R)\le R(R+1)N(R).
$$

## Growth in balls and shells

At integer radius $j$ use subscripts for evaluation. Each pair
contributes at most $2j-1$ to the increment $M_j-M_{j-1}$. Combining
this with the lower bound for $2M_j$ yields

$$
(j^2-5j+2)M_j\le j(j-1)M_{j-1}.
$$

For $j\ge7$ this implies $(j-6)M_j\le(j-2)M_{j-1}$. Choose
$C=1+|M_6|$. Inductively $M_j\le C(j-5)^4$ for $j\ge6$, since
$(x+4)x^3\le(x+1)^4$ at $x=j-6>0$. This argument works even if
some initial truncations are empty. It gives $N_j\le4Cj^2$.
Subtracting the upper deficit bound at $j-1$ from the lower one at $j$
gives

$$
j(j-1)(N_j-N_{j-1})\le2(M_j-M_{j-1})\le2(2j-1)N_j.
$$

Consequently $N_j-N_{j-1}\le32Cj$ for $j\ge6$. See
[Growth](../../TDCSG/Smoothing/Growth.lean), `FiniteOnBalls.pairCount_growth`.

## A lower bound at every realized radius

Suppose $S$ has $m$ points at distance $r>0$ from zero. Starting
at any of them, two of the first $m+1$ iterates coincide. By
injectivity there is a return after $1\le k\le m$ steps. Therefore
$kf(r)$ is a nonzero integer and $1\le m|f(r)|$.
This is `FiniteOnBalls.fiber_card_lower`. For $r\ge6$ the unit
shell ending at $\lceil r\rceil$ contains all $m$ points. By the
linear bound, $r|f(r)|$ stays uniformly away from zero on these
radii. A nonempty locally finite invariant set would have to be
unbounded by `Forward.infinite`, contradicting the decay hypothesis.

## From one circle to density

The counting theorems leave the following separate geometric step.
For a closed invariant set $K$ containing a circle of radius $R>0$,
consider the closed set $T$ of centres of all such circles in $K$.
On a circle not centred at a generator, strict radial variation
allows at most countably many points with rational turn, since any
two circles with distinct centres meet in at most two points.
Irrational turns and passage to limits would make $T$ invariant
under all rotations about either generator. A point $x$ of $T$
nearest a nonreal $y$ must then satisfy
$\Im((x-c)\overline{(y-c)})=0$ for both $c=0,1$, forcing $x=y$.
Closedness would give the whole plane. This geometric argument also
requires a full circle from the bounded accumulation found above.

## A shell with little variation forces many points

Suppose both profiles are injective on the positive radii. Fix
$j\ge10$ and an integer $K\ge6$. Suppose that on $[j-5,j+5]$
any two values of each profile differ by less than $1/K^2$.
If $S$ contains a point of norm in $[j,j+2]$, then

$$
K^2\le 4\bigl(N(j+5)-N(j-5)\bigr).
$$

See `FiniteOnBalls.shell_lower` in [Shell](../../TDCSG/Smoothing/Shell.lean).

For a fixed centre, call a realized radius small if there are at most
$K$ points there. Each small radius has a period at most $K$ by
`FiniteOnBalls.fiber_period`. For any two such radii, multiplying their
turn difference by the product of the periods gives an integer of
absolute value strictly less than one. Thus their turns coincide.
Injectivity allows at most one small realized radius per centre in
the interval.

At the starting left radius there are at least three points, since
a nonzero turn strictly smaller than half a revolution cannot return
in one or two steps. Each right radius accounts for at most two of
these points by the [two-circle intersection](../../TDCSG/Smoothing/Circle.lean).
All right radii reached this way lie in $[j-1,j+3]$. At least one
has more than $K$ points. Switching back to the left, these points
give more than $K/2$ distinct left radii in $[j-2,j+4]$. Losing at
most one small radius leaves at least $K/4$ radii with more than
$K$ points each. These left fibres are disjoint, and every one is
strictly beyond the excluded inner boundary of the shell.

This estimate uses local variation in place of decay towards zero.
Combined with the linear shell estimate, it rules out such a window
when $K^2$ is sufficiently large relative to $j$. Finding that window
for both profiles and forcing a visit to it are separate steps.
