# The large-radius depth decagon and Penrose density

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For the interior fivefold orbit of zero, the limiting internal body is a
regular decagon for every $r\ge25/8$. An explicit outer decagon bounds
the body at all radii, and the body is strictly smaller for
$r<\sqrt{16-3\sqrt5}$ wherever it is defined. At each radius of left
continuity, the body also controls the density of Penrose vertices an
unfiltered golden zoom can contain. The optimal fraction in the
large-radius regime is $1/(5\sqrt5)$, attained at a
[matched scale](walls-zoom-boundary.md#attaining-the-one-tiling-optimum-without-using-the-boundary).
These are written arguments. Lean checks the finite root enclosures and rational
interval comparisons for the large-radius construction.
[Depth and continuity](walls-depth-window.md) · [Independent review](referee-report-depth-window.md#decagon-and-penrose-density)

## An upper bound from signed turns

Let $\zeta=e^{2\pi i/5}$ and let the star embedding send $\zeta$ to
$\zeta^2$. Write $D=1-\zeta$, $E=\zeta D$, $\varphi=(1+\sqrt5)/2$ and
$\tau=\varphi-1$. The allowed translation module is
$M=2E\mathbb Z[\zeta]$. The body $K_r$ is the closed convex hull of
subsequential limits of $x^\star/N$ for translation endpoints $x$ in
a fixed smaller central patch among all endpoints at signed depth
at most $N$.

Delete idle letters along the trajectory. Write the inverse of an
unrestricted prefix as $z\mapsto u z+p$, with $u=\zeta^j$. After a
turn about $c=\pm1$, the next inverse slope $u'$ is a neighbour of
$u$ on the five-cycle. The next translation part and the centre of
the test in starting coordinates are
$$
 p'=p+(u-u')c,\qquad b=p+uc.
$$
The displacement per active letter is one of $\pm\zeta^jD$.
For a word ending in a pure translation by $x$, $p=-x$. Let $a_j$
be a subsequential limit of the signed number of steps along
$\zeta^jD$ divided by $N$. Physical boundedness and the letter
budget give
$$
 \sum_j a_j\zeta^j=0,\qquad \sum_j |a_j|\le 1 .
$$
The corresponding internal velocity is
$-D^\star\sum_j a_j\zeta^{2j}$. For a general endpoint the relation
is $p=-ux$. The additional rotation of the internal velocity
preserves the outer decagon obtained below.

Every extreme point of this real polytope has exactly three nonzero
entries. A nonzero point with slack in the absolute-value bound can
be scaled in both directions. With four or more nonzero entries,
one can perturb in both directions preserving the two real kernel
conditions and the signed linear expression for the absolute-value
sum. Fewer than three entries allow only the zero vector, which is
the midpoint of opposite nonzero vectors in the polytope.

Up to rotation and overall sign, the two possible triples and
their weights are
$$
 (0,1,2)\ \frac{(1,-\tau,1)}{2+\tau},
 \qquad
 (0,2,4)\ \frac{(1,\varphi,1)}{2+\varphi}.
$$
Use $\zeta+\zeta^{-1}=\tau$ and
$\zeta^2+\zeta^{-2}=-\varphi$. The star sums of the two numerator
vectors are $-\sqrt5\,\zeta^2$ and $\sqrt5\,\zeta^4$, respectively.
Thus $K_r$ lies in the convex hull of the ten vertices
$$
 \pm\zeta^j D^\star\frac{\sqrt5}{2+\tau},\qquad 0\le j<5 .
$$
The second triple projects onto the same rays, with the smaller
radius $|D^\star|\sqrt5/(2+\varphi)$. The outer circumradius is
approximately $1.62459848$ in internal distance per letter.

## A vertex with strict tests

Set $A=\zeta^{-1}D$ and $B=\zeta D$, so $A+B=\tau D$.
A block starts with $u=1$ and $p=sD$, initially $s=0$. Choose
$k=2$ for $s<2-3\tau$ and $k=1$ otherwise. The arrows refer to
the exponent of the inverse slope $u$. The forward letters $a,b$
turn clockwise by $2\pi/5$ about the left and right centres.

| Subpath | Physical centres | Signed forward letters | Repetitions |
| --- | --- | --- | ---: |
| $0\to-1\to0$ | $-1,+1$ | $a^{-1},b$ | $k$ |
| $0\to1$ | $-1$ | $a$ | 1 |
| $1\to2\to1$ | $+1,-1$ | $b,a^{-1}$ | $k$ |
| $1\to0$ | $+1$ | $b^{-1}$ | 1 |

The first round trips contribute $2kA$, the next crossing $-D$,
the second round trips $2kB$, and the final crossing $-D$.
Consequently
$$
 s'=s+2(k\tau-1).
$$
On $[-\tau,\tau)$ this is rotation by $2(\tau-1)$ modulo $2\tau$.
Its angle as a fraction of the circumference is $-\tau$, so it
returns arbitrarily close to zero. Boundedness of $s$ also gives
mean repetition count $\varphi$. Using $\tau^\star=-\varphi$,
the physical displacement of the forward translation is $-p$ and
the internal velocity along the returning subsequence tends to
$$
 D^\star\frac{\varphi^2+1}{2\varphi+1}
 =D^\star\frac{\sqrt5}{2+\tau}.
$$
The denominator comes from the $4k+2$ signed turns in each block.

At each letter, the pulled centre is $b=p+uc$ and the update is
$p'=b-u'c$. Every such centre is within $3.11$ of
$w=-1.44-1.77i$. For fixed $k$ each centre depends affinely on $s$,
so convexity reduces the tests to the four branch endpoints.
The rational interval calculation gives the following upper bounds
on the squared maxima, rounded upwards.

| $k$ | $s$ | Tests | Upper bound for $\max |b-w|^2$ |
| ---: | --- | ---: | ---: |
| 2 | $-\tau$ | 10 | 9.660148445 |
| 2 | $2-3\tau$ | 10 | 9.664181165 |
| 1 | $2-3\tau$ | 6 | 9.611214892 |
| 1 | $\tau$ | 6 | 9.115234619 |

The calculation encloses the real and imaginary parts of $\zeta$
and $\zeta^2$ and the real number $\tau$ by rational intervals of
half-width $10^{-6}$. Addition, negation and multiplication enclose
the resulting coordinates. The minimum and maximum of four endpoint
products bound each product, and the square of either endpoint
bounds a coordinate square from above when it is the larger square.
The upper bounds are all below $3.11^2$. The same tests therefore
pass strictly at $25/8$ from any site within $0.01$ of $w$.
[Lean interval check](../../scripts/critical-radius/DepthDecagon.lean)

Choose such a site $q$ in $M$ by density. This ball lies in the open
left disk, and the strict endpoint theorem realizes the pure
translation $z\mapsto z+q$ at zero by a fixed word at a smaller radius.
After a returning sequence of blocks the site is $q-sD$ with $s$
arbitrarily small. The reverse of the fixed word works there by its
strict margin at $q$. The complete motion is the pure translation
by $-sD$. The fixed words at either end give bounded added cost and
their final endpoints approach zero. Hence the specified vertex
belongs to $K_{25/8}$ in every smaller positive central patch.
The continuity and symmetry result applies at $25/8$ and gives the
other nine vertices. Nesting and the upper bound then give equality
with the decagon at every larger radius.
[Strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean) · [Continuity and symmetry](walls-depth-window.md#the-limiting-convex-body)

## A lower bound on decagon saturation

An outer vertex cannot occur when $r<\sqrt{16-3\sqrt5}$.
For the vertex just constructed, the physical-kernel polytope has
one preimage of the vertex. Only the extreme point supported on
the signed steps $A,-D,B$ projects to that extreme point of the
decagon. The normalized displacement limit set is compact, so an
extreme point of its convex hull must occur in that limit set.
Along an approximating sequence the absolute-value sum tends to
one. The total signed contribution on the three prescribed edges
tends to the full budget. Hence all but $o(N)$ letters use these
three edges with the prescribed signs.

Within a consecutive run of such letters the inverse slope walks
on the path $-1,0,1,2$. Between a crossing $1\to0$ and the next
crossing $0\to1$ it takes $k$ round trips to $-1$. If $p$ denotes
the translation part just after the first crossing, the two tested
centres are $p+1$ and $p+2kA-1$. Both must be within radius $r$ of
the same seed. Their distance is $2|kA-1|$, strictly increasing
with $k\ge0$ because $\operatorname{Re}A<0$. Already for $k=2$,
$$
 |2A-1|^2=|2\zeta^{-1}-3|^2=13-6\tau=16-3\sqrt5.
$$
Thus each such pair of middle crossings encloses at most two
$A$-edge letters at smaller radii. At either end of a good run the
unmatched $A$-edge letters have bounded length, because their
increments have the same nonzero direction and the inverse
translation part of every legal prefix satisfies $|p|\le r+1$.
There are $o(N)+1$ good runs. The $A$-edge count can therefore
exceed the middle-edge count only by $o(N)$, while the unique
extreme point requires their ratio to tend to $1/\tau=\varphi>1$.
This gives a strict containment at smaller radii. The saturation
radius is between $\sqrt{16-3\sqrt5}$ and $25/8$. This argument
leaves open whether a smaller body can itself be a regular decagon.

## Golden zoom and a density constant

Let $r>R=\sqrt{3+\varphi}$ be a left-continuity radius and put
$K=K_r$, $O=\mathbb Z[\zeta]$. Take even integers $j$ through
multiples of a fixed period for which $\varphi^j\equiv1\bmod M$.
Such a period exists because $\varphi$ is a unit and $O/M$ is
finite. For $\lambda>0$ consider the unfiltered sets
$$
 \varphi^j D_{\lfloor\lambda\varphi^j\rfloor}(r).
$$
On each bounded physical set there are only finitely many possible
sites, since the internal coordinates of scaled sites are bounded
as well. Scaling back sends the internal coordinate of a fixed
$x$ to $\varphi^j x^\star$ and preserves the five classes. Outer
inclusion and interior filling show that every diagonal local
limit contains all class points with internal coordinate in
$\operatorname{int}(\lambda K)$ and only those with coordinate
in $\lambda K$. For other even residue phases use the five classes
multiplied by that unit. Outside a countable set of $\lambda$ no
class point meets the boundary, so the limit on this phase is
unique. The counting results below allow any choices at boundary
sites.
[Depth-window filling](walls-depth-window.md#the-limiting-convex-body)

For an ideal $I\ne0$ of $O$, write
$\Lambda_I=\{(x,x^\star):x\in I\}$. A single coset with bounded
Jordan measurable internal window $W$ has planar density
$|W|/\operatorname{covol}(\Lambda_I)$ in expanding physical disks.
Multiply both coordinates by a golden unit whose physical size is
comparable to $L^{-1/2}$ for a physical radius $L$. The lattice is
preserved and both dimensions of each plane grow on the scale
$\sqrt L$. Counting bounded fundamental cells gives the volume
ratio, since the boundary collars have negligible relative volume.
This holds uniformly in translations. Applied with a fixed
positive-area Jordan measurable physical patch $\Omega$ strictly
within $|x|<r-R$ and growing internal window $NK$, the same argument
uses the inverse scaling. The depth theorem sandwiches the endpoint
count between counts for $(1-\varepsilon)NK$ and
$(1+\varepsilon)NK$. Thus
$$
 \lim_{N\to\infty}\frac{\#(D_N(r)\cap\Omega)}{N^2|\Omega|}
 =\frac{5|K|}{\operatorname{covol}(\Lambda_M)}.
$$
One can measure the body area without identifying any tiles.
For zoom limits the boundary choices also have density zero by
arbitrarily small Jordan measurable collars of $\partial(\lambda K)$.

## The fraction belonging to a Penrose tiling

Let $P$ be the convex hull of the fifth roots. Consider an entire
similarity image $a+d\mathcal P$ of a generic or one-sided
four-window Penrose tiling in one zoom limit, with $d\ne0$.
Conjugation covers a reflected tiling. For any one of its rhombs,
all four vertices occur together at sufficiently late stages in
a common bounded crop. Scaling back and applying the rhomb
obstruction shows that every edge belongs to $M$, since the
golden scaling is a unit. It follows that $d\in M$, $a\in O$,
and the connected tiling lies in one class.
[Rhomb scale obstruction](physics-single-seed.md#a-restriction-on-rhomb-scale-at-every-radius)

Write $J=[M:dO]\ge1$. The windows $W_i=P,-\varphi P,\varphi P,-P$
are on four distinct cosets modulo $(1-\zeta)O$ of index five.
Each internal window is the closure of its admitted internal
points, since the internal ideal projection is dense. Hence
$\lambda K$ contains a translate of $d^\star H$, where
$H=\operatorname{conv}(\varphi P\cup-\varphi P)$ is the regular
decagon of circumradius $\varphi$. Central symmetry and convexity
also give containment of the centred copy. Each Penrose layer
contributes one fifth of the density of its window on the
$dO$ lattice. The full zoom limit has five $M$ classes, so the
fraction of its points belonging to the embedded tiling is
$$
 \frac{|d^\star|^2\sum_i |W_i|}{25J|\lambda K|}
 =\frac{1}{5\sqrt5\,J}\frac{|d^\star H|}{|\lambda K|}
 \le\frac{1}{5\sqrt5}.
$$
The area ratio $\sum_i|W_i|/|H|$ is
$\varphi(1+\varphi^2)/\varphi^2=\sqrt5$.
[Four-window conventions](walls-penrose-window.md)

Let $h$ be the radial reach of $K$ in direction $E^\star$ and
$H_0$ the regular decagon of circumradius $h$ in that orientation.
The exact supremum of the fractions over $\lambda>0$ and the
local limits and placements is
$$
 \frac{|H_0|}{5\sqrt5\,|K|}
 \ \in\
 \left[\frac{\cos^2(\pi/10)}{5\sqrt5},\,\frac{1}{5\sqrt5}\right]
 \ \simeq\ [0.08090,\,0.08944].
$$
For the lower bound take $d=2E$, $a=0$, and a one-sided tiling
with zero limiting internal displacement. As $\lambda$ decreases
to $|d^\star|\varphi/h$ from above its entire vertex set stays in
the strict window. The angle of $E^\star$ is $7\pi/10$, an axis
of reflection of $K$, so radial reach equals support in that
direction by reflecting and averaging. The symmetry gives
$H_0\subset K$ and puts $K$ in the regular decagon of apothem $h$
with a side normal along $E^\star$. The two areas give the interval
above.

Every $J\ge2$ gives a fraction at most $1/(10\sqrt5)$, below the
index-one construction. If $J=1$, write $d=2E v$ for a unit $v$.
The algebraic integer $v/\bar v$ has all conjugate moduli one.
Its powers range over a finite set since all their coordinates
stay bounded in the cyclotomic lattice. It is therefore a root
of unity, one of $\pm\zeta^j$. Indeed adjoining a primitive root of
order $m$ already in $\mathbb Q(\zeta)$ would give a primitive root
of order $\operatorname{lcm}(5,m)$ there. Only $5$ and $10$ among
multiples of five have totient at most four. Reduction modulo
$1-\zeta$ excludes the minus sign, since $v$ and $\bar v$ have the same nonzero
residue there. The argument of $v^\star$ is thus a multiple of
$\pi/5$. The index-one decagons all have orientation $H_0$, so
the largest possible area ratio is $|H_0|/|K|$.

For $r\ge25/8$ the exact depth decagon has this same orientation
because $E^\star=\zeta^2D^\star$. The maximum is then
$1/(5\sqrt5)$. The [boundary and covering proof](walls-zoom-boundary.md)
gives attainment by changing affine class, the sharp rate for
unions of complete tilings and an exact boundary rule for $r\ge200$.
The saturation radius, the boundary rule at smaller radii and
the status of scattered rhombs in a finite crop remain separate questions.
