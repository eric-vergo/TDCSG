# Reaching the central ball at order seven

Eric Vergo and OpenAI GPT-6.3 Astra

Write $D_r$ for the union of the closed disks of radius $r$ about $-1$ and $1$.
Put
$$
N=\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}.
$$
The [reach theorem](../../TDCSG/Supercritical/SevenTriangle.lean#L227)
sends every point of $D_N$ into the closed ball $|z|\le43/100$ by legal
turns. The argument applies to finite and infinite orbits alike.
The [strict version](../../TDCSG/Supercritical/SevenTriangle.lean#L259)
starts in either open disk and uses a single radius below $N$ throughout,
provided the upper corner is unreachable below $N$.

## A sector for all equal orders at least six

For $n\ge6$ set $\alpha=\pi/n$, $\tau=\tan\alpha$, $c=\cos(2\alpha)$ and
$s=\sin(2\alpha)$. The [sector theorem](../../TDCSG/Supercritical/SevenTriangle.lean#L205)
works at any radius $r$. Enlarge the orbit by negation and conjugation. These
symmetries preserve norms and map legal paths to legal paths, so any path
into a central ball transfers back to the original orbit.

Among the points of this enlarged orbit in the left disk, choose one whose
squared distance to $-1$ is less than the infimum plus one. Such points exist
because negating the right disk gives the left disk. Take the power of the
left turn that points most nearly toward $1$, then conjugate if necessary.
The result $x+iy$ satisfies
$$
0\le y\le(1+x)\tau,\qquad x\le1/4.
$$
The angular error is at most $\alpha$. The bound on $x$ follows because
negation would otherwise reduce squared left distance by $4x>1$, while
keeping the point in the left disk.

If $x\le0$, reflection across the imaginary axis puts the point in the
triangle with vertices $0,1,i\tau$. For $x\ge0$ only $y>(1-x)\tau$ needs
attention. The right disk contains the point since the right centre is
closer. One counterclockwise turn there, followed by conjugation, gives
$$
x'=1+c(x-1)-sy,\qquad y'=s(1-x)-cy.
$$
Using $s=\tau(1+c)$ and $s\tau=1-c$, we have
$$
x'\ge(2c-1)x\ge0,\quad y'\ge\tau(1-3x)\ge0,\quad
y'-(1-x')\tau=(1-x)\tau-y\le0.
$$
Here $c\ge1/2$ is the reason for the order restriction. This puts the
representative in the same triangle.

## Four paths

Now take $n=7$. Write $ij$ for the point $(i/4,j\tau/4)$.
The [four-triangle certificate](../../TDCSG/Supercritical/SevenCover.lean#L229)
reads each word from left to right. Lowercase $a,b$ are clockwise turns
about $-1,1$ respectively, and uppercase letters denote inverses.

| Vertices | Word |
| --- | --- |
| $00,30,22$ | babABA |
| $40,22,30$ | babba |
| $22,13,00$ | bab |
| $13,04,00$ | ABAABA |

In coordinates $(X,Y)=(x,y/\tau)$, the line $Y=X$ divides the triangle
in two. The line $4X+2Y=3$ divides the lower part and $Y=3X$ divides the
upper part. On each piece the proof writes the seed as a convex combination
of the three listed vertices.

At every vertex except $04$, the whole word is legal at radius $2$.
At $04$ it is legal at radius $N$. All twelve vertex paths end at norm
at most $43/100$. Each global turn is affine, so every intermediate point
of the combined path is the same convex combination of the corresponding
intermediate points. The triangle inequality gives a common legal radius
equal to the weighted average of the vertex radii. Since $2<N$, this is
strictly below $N$ unless the seed is $04$.

## Exact arithmetic

The [radius computation](../../TDCSG/Supercritical/SevenCoverBounds.lean)
uses $w=2\cos(2\pi/7)$ and its cubic $w^3+w^2-2w-1=0$. In particular
$(w+2)(w^2-w)=1$ and
$$
N^2=4w^2-8w+8,\qquad 1.623576155885+43/100<N.
$$
For $\zeta=e^{2\pi i/7}$ the tip is
$i\tau=\zeta-\zeta^2+\zeta^3-\zeta^4+\zeta^5-\zeta^6$.
Thus all vertices and intermediate points fit the
[seven-coefficient model](../../TDCSG/CriticalRadius/SevenUpper.lean)
with denominator $16$. Multiplication by a root of unity cycles the
coefficients. For a displacement $v$ the arithmetic computes
$Q=512|v|^2$ as an integer quadratic in $w$ by conjugation and cyclic
convolution. The tests are $Q\le2048$ or $Q\le512N^2$ for the turns and
$625Q\le59168$ for the target. The kernel checks the sign bounds using
the rational isolating interval for $w$, including exact zero.

Finally, a seed in an open disk already belongs to some $D_r$ with
$r<N$. The sector reduction uses that radius. If its representative is
$04$, undoing the symmetries gives one of the two tips, and the tips are
in the same orbit at radius $2$. Otherwise the certificate gives a second
radius below $N$. Taking the larger of the two path radii proves strict
reachability in this case.
