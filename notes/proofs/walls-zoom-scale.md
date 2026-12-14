# Depth and scale just above the fivefold critical radius

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The seed is zero, the disk centres are `−1, 1`, and each signed letter
is one clockwise or counterclockwise fifth-turn in its closed disk.
Write $R=\sqrt{3+\varphi}$, $\tau=\varphi-1$, $\zeta=e^{2\pi i/5}$,
$E=\zeta-\zeta^2$, $p=-E$, and $\epsilon=r-R$. An uppercase letter denotes
an inverse turn. Let $D_N(r)$ contain the distinct endpoints after at
most $N$ signed letters. Write $x^\star$ for the embedding
$\zeta\mapsto\zeta^2$. The five affine classes are
$A_j=\zeta^j-1+M$, where $M=2E\mathbb Z[\zeta]$.
[Single-seed classification](physics-single-seed.md) ·
[Fixed-radius depth theorem](walls-depth-window.md)

## Finite-depth freezing

If $x\in D_N(s)$ for any radius $s$, a critical disk test with
$d=|x-c|>R$ satisfies
$$
  1\le ((2N+1)^2+3)(d^2-R^2).
$$
The squared norm of $x-c$ is a quadratic integer with conjugate
$|x^\star-c|^2$. Its difference from $R^2$ therefore has a
nonzero integer norm. Deleting idle letters and using the affine
word bound gives $|x^\star|\le 2N$. Since $-1<1-\varphi<0$,
the absolute conjugate of the difference is at most $(2N+1)^2+3$.
[Lean gap and freezing theorems](../../TDCSG/Walls/ZoomScale.lean)

For $s\ge R$, if $((2N+1)^2+3)(s^2-R^2)<1$, every word
of length at most $N$ has the same endpoint at $R$ and $s$.
The next disk test at each such endpoint also agrees. In particular
$\epsilon(N+1)^2<1/28$ suffices. A rim equality at $R$ already
passes, so it stays active.

For any pair of radii $r<s$ at fixed orders, a change of itinerary
by depth $N\ge1$ occurs exactly when some old prefix site
$x\in D_{N-1}(r)$ has a test distance in $(r,s]$. At the first
difference the prefix site is common. Conversely, follow an old
word to the site and append that letter. Either the old word
changes earlier at $s$, or the added test changes there.
The same argument applies to a seed other than zero.

## A new test and a genuinely new endpoint

Take both orders $m,n\ge3$ and any seed in the union at the old
radius $r>0$. Let $J$ be the least changed test depth and $D$ the
least depth at $s$ of an endpoint outside the whole old union. For
finite $J$,
$$
 J\le D\le J-1+\lfloor\max(m,n)/2\rfloor .
$$
Just before the first change, the common site has distance in
$(r,s]$ from the newly active centre. Among the powers of that
turn, choose the one placing the displacement within half a
step of the direction away from the other centre. The angle
there is at most $\pi/3$, so the cosine law makes the distance
to the other centre strictly larger than the distance to the
active centre. The chosen power cannot be the identity because
the old site lies in the old union. Its shorter signed spelling
has length at most half the order rounded down and stays active
throughout at $s$. The union is invariant at $r$. Thus the first
endpoint absent from the entire old orbit and the first endpoint
absent from the old depth set both have depths between $J$ and $D$.

## Fibonacci estimates

Use $F_0=0$, $F_1=1$. The recurrence gives
$F_j\tau-F_{j-1}=(-1)^{j-1}\tau^j$. For $j\ge2$ the integer
vectors $(F_j,F_{j-1})$ and $(F_{j+1},F_j)$ have determinant $\pm1$
by the same recurrence. If $0<q<F_{j+1}$, express any $(q,m)$ in
this basis with integer coefficients $a,b$. Its approximation
error is $|q\tau-m|=\tau^j|a-b\tau|$. For $b=0$ we have $a\ge1$.
For $b\ge1$ the upper bound on $q$ forces $a\le-1$.
For $b\le-1$ positivity of $q$ forces $a\ge1$.
In each case $|a-b\tau|\ge1$.

The first $F_j$ iterates of circle rotation by $\tau$ are also a
uniform $O(1/F_j)$ net. Replacing $\tau$ by $F_{j-1}/F_j$ gives
an equally spaced grid, by the determinant identity. Each
iterate moves by at most $\tau^j$ under this replacement.
Here $F_j\asymp\tau^{-j}$ by the Fibonacci formula and the
ratio of successive $F_j$ is bounded. The net statement applies
with any starting phase. On the critical chord the parameter
$t$ of $tE$ has circumference two and a forward return adds
$2\tau$ modulo two. Each return, in either direction, costs at
most six letters, and its unrestricted action is a translation.
[Three checked branch words](../../TDCSG/CriticalRadius/Five/Chord.lean) ·
[Translation covers](../../TDCSG/Family/SplitChordExamples.lean)

## The sharp global transition

Take $j=9,15,21,\ldots$ and $d=\tau^j$. The word ABA from zero
gives $\tau^2E$. Its successive squared tests are
$1$, $7-2\varphi$, $15-8\varphi$, all strictly below $R^2$.
Use $(F_j-2)/2$ inverse chord returns. The Fibonacci identity
and the even parity of $F_j$ give parameter $\tau-d$ modulo
two, using that $F_{j-1}$ is odd. A clockwise right turn
(letter b) gives $E-d\zeta^{-1}E$. At $d=0$ its squared test
is $5-3\varphi$, so it is strict for small $d$.

Start the nominal forward rotation at $t_0=1$ and take
$K=(F_{j-1}-1)/2$ returns, carrying the constant displacement
$-d\zeta^{-1}E$ through each branch translation. Put
$b=-\tau$ and $c=1-2\tau$. For $0\le i<K$, representatives
$t_i\in[-1,1]$ satisfy the following distances.

- To $b$, the lower bound is $\tau^{j-2}$, since the difference
  has the form $(2i+1)\tau-m$ with integer $m$ and
  $0<2i+1<F_{j-1}$.
- To $c$, the lower bound is $2\tau^{j-3}$, since the difference
  has the form $2((i+1)\tau-m)$, with $i+1\le K<F_{j-2}$.
- To either end, the lower bound for $i>0$ is $2\tau^{j-3}$
  by the same argument with $i$ in place of $i+1$.

Thus the only needed shifted branch intervals are
$[-1+5d/2,b-5d/2]$, $[b+5d/2,c-5d/2]$ and $[c+5d/2,1]$,
since $\tau^{-2}>5/2$ and $2\tau^{-3}>5/2$.
For fixed $d$, each squared test is convex in $t$. It suffices to
check the displayed interval endpoints. The table lists all tests
equal to $R^2$ at the limiting endpoints. If $z$ is the limiting
pre-letter site, $g$ its prefix slope and $C$ that test centre, the
two derivatives are $2\Re(\overline{z-C}\,gE)$ and
$-2\Re(\overline{z-C}\,g\zeta^{-1}E)$.

| Branch | Limit | Test | $\partial_t$ | $\partial_d$ |
| --- | --- | ---: | ---: | ---: |
| AABAB | $b$ | 3 | $5$ | $4-3\varphi$ |
| AABAB | $b$ | 4 | $\sqrt5$ | $2+\varphi$ |
| ababb | $b$ | 2 | $-\sqrt5$ | $-2-\varphi$ |
| ababb | $b$ | 3 | $-5$ | $3\varphi-4$ |
| abaBAB | $c$ | 5 | $-\sqrt5$ | $5$ |
| abaBAB | $c$ | 6 | $-5$ | $\sqrt5$ |
| abaBAB | $1$ | 1 | $5$ | $-\sqrt5$ |
| abaBAB | $1$ | 2 | $\sqrt5$ | $-5$ |

For checking the table, write $H=5-3\varphi$, $I=11-5\varphi$,
$U=25-13\varphi$ and $V=41-25\varphi$. The lists of unshifted
squared test distances, at the lower and upper endpoints in
each branch, are respectively
$$
 (H,H,I,U,V),\ (H,H,R^2,R^2,H);\qquad
 (H,R^2,R^2,H,H),\ (V,U,I,H,H);\qquad
 (V,U,I,H,R^2,R^2),\ (R^2,R^2,H,I,U,V).
$$
These follow by applying $z\mapsto C+\zeta^{\pm1}(z-C)$
from left to right and using $\zeta+\zeta^4=\tau$ and
$\zeta^2+\zeta^3=-\varphi$. Along a shifted endpoint
$t=t_{\mathrm{end}}+h d$, the derivative in the table becomes
$h\partial_t+\partial_d$. Using $h=5/2$ at lower endpoints,
$-5/2$ at internal upper endpoints and $0$ at $1$ makes all
the listed derivatives strictly negative. Strict tests stay
strict by continuity. So all $K$ shifted returns are legal
at $R$ for sufficiently large $j$.

The nominal parameter after $K$ returns is $-\tau-\tau^{j-1}$,
using the even-index Fibonacci identity and the odd parity of
$F_{j-2}$. The clockwise left turn (letter a) is strict near the
nominal limit $-\tau E$ and maps that limit to $p$. It gives
$$
 x_d=p+d v,\qquad v=-(\varphi+\zeta^{-1})\zeta^{-1}E
    =3+2\zeta+3\zeta^2+2\zeta^3.
$$
Direct expansion gives
$\Re(\overline{p-1}\,v)=0$ and $|v|^2=8-\varphi$. The next
right-disk test therefore has squared distance exactly
$R^2+(8-\varphi)d^2$. Choose the largest sufficiently small
$d$ in this geometric sequence with
$(8-\varphi)d^2\le (R+\epsilon)^2-R^2$. Its square is comparable
to $\epsilon$ because successive values have ratio $\tau^{12}$.
Apply the inverse right turn B at the larger radius. At $p$ this
turn has squared distance $9-\varphi$ from the left centre,
so the endpoint still exceeds $R$ on the left for small $d$.
The turn preserves its too-large distance on the right.

The entire pre-test word has length $O(F_j)=O(1/d)$.
The freezing theorem supplies the lower bound. Consequently the
first change of itinerary, the first new endpoint in the depth
image, and the first endpoint outside the entire old orbit all
occur at depth $\Theta(\epsilon^{-1/2})$ as $\epsilon\downarrow0$.
For order five their first depths differ by at most one signed
letter. The written construction concerns global depth and uses
an exit near the disk rim.
[Exact 36-turn tangent site and 37-turn exit in Lean](../../TDCSG/Walls/ZoomScaleWitness.lean)

### A transverse witness on the selected chord

The first branch AABAB itself also supplies witnesses. For
$k=1\pmod6$ sufficiently large, follow $(F_k-1)/2$ forward
returns from zero to $(b+\tau^k)E$. The odd Fibonacci identity
and the even parity of $F_{k-1}$ give this parameter. Take the
first three letters AAB. At $b$ the first two tests are strict,
the third and fourth equal $R$, and their squared derivatives
are $5$ and $\sqrt5$. With $0<\tau^k\le\epsilon/|E|$, the
first three turns pass at $R+\epsilon$ by the
$|E|\tau^k$ replay bound. The third test exceeds $R$ and is
preserved by its turn. The fourth test is the distance of the
new site from the other centre and exceeds $R$ as well.
For small $\epsilon$ choose the least $k\ge7$ with $k\equiv1\pmod6$ satisfying
the replay bound. Then $\tau^k\asymp\epsilon$, so this witness
uses $O(1/\epsilon)$ letters. For this contact
and the selected chord itinerary the Fibonacci lower bound and
the nonzero derivatives also force the inverse scale.

## Discrete thresholds and oscillation

Let $G_N$ be the least positive excess of a squared test over
$R^2$ at a critical site of depth at most $N-1$. A change through
depth $N$ occurs exactly when the squared radius increment $s$
is at least $G_N$. For all large $N$ the gap and tangent construction
give $G_N\asymp N^{-2}$. The gap proof also gives
$|G_N^\star|=O(N^2)$, so their quadratic norms are bounded.

Since $\tau^6$ is a totally positive unit of norm one, rescale
each $G_N$ by a power of $\tau^6$ into $[1,\tau^{-6})$. Its
conjugate remains bounded by the norm bound. The simultaneous
embedding of $\mathbb Z[\varphi]$ is a planar lattice, so there
are finitely many normalized values. The thresholds now lie in a
finite union of sequences $c_i\tau^{6k}$. Including transitions
between adjacent powers, every strict drop has ratio bounded above
by a common $q<1$.

Thus $N^2G_N$ has distinct liminf and limsup. Indeed, strict drops
occur infinitely often, and their absolute size after scaling is
bounded below for large $N$. Every upward step has size $O(1/N)$
because $G_N$ is nonincreasing. Upward crossings of each intermediate
level at arbitrarily large indices therefore give every point of the
interval between the liminf and limsup as a subsequential limit.

For the least changed test depth $J(s)$, on a plateau where
$J(s)=j$, the values of $sJ(s)^2$ run through
$[j^2G_j,j^2G_{j-1})$. The first and last indices of each constant
run of $G_N$ show that the limit inferior and superior are the same
as for $N^2G_N$, since $j/(j-1)\to1$. As $s$ decreases toward zero,
these plateaux are traversed continuously downwards with jumps
upwards. Arbitrarily late downward crossings again give the
entire interval. The same squared-depth limit set holds for first
new endpoints, since their depths differ from $J(s)$ by at most
one. For the physical radius excess use $s=2R\epsilon+\epsilon^2$.
This proves nonconvergence of $\sqrt\epsilon$ times each first
depth, with a nondegenerate interval of subsequential limits.

For the constructed tests the quadratic norm of the excess is
$55$. More generally every nonzero excess has norm divisible by
five and odd. The offset from the disk centre is congruent to
$\zeta^j$ modulo $2$ in $\mathbb Z[\zeta]$, so its squared norm is
congruent to $1$ and the excess to $\varphi$. These same congruences
hold in $\mathbb Z[\varphi]$ by comparing coefficients in the
power basis, where $\varphi=-\zeta^2-\zeta^3$. Modulo $1-\zeta$
the offset is a sign and $R^2$ reduces to $1$, since the quotient
is $\mathbb F_5$ and $\varphi$ reduces to $-2$. The star embedding
preserves this ideal. The product of the excess and its conjugate
is therefore odd and reduces to zero in $\mathbb F_5$.

## Uniform depth on the shrinking central patch

For some absolute $C,c_0>0$, for $0<\epsilon\le1$ and every
$x\in\bigcup_j A_j$ with $|x|\le c_0\epsilon$, the least depth from
zero satisfies
$$ L_{R+\epsilon}(x)\le C (|x^\star|+\epsilon^{-1}). $$
The following construction uses all five affine classes.

1. Put $\delta=\epsilon/100$, and use the Fibonacci net to
   carry zero by a phase-one chord translation $u$ to $a$ with
   $|a-p|<\delta$, at cost $O(1/\delta)$.
   Start a second word $g$ at $p$ with the inverse left turn.
   It lands on the same chord with slope $\zeta$. Use the net
   again to return within $\delta$ of $p$ while retaining that
   slope, at the same cost. The words $u$ and $g$ are valid
   at $R$ at their respective starting sites.
2. For a basis scale $s_k=2E\tau^k$ choose
   $\tau\delta<|s_k|\le\delta$.
   The two critical chord translations by $s_k$ and $\tau s_k$
   admit length bounds $a_k,b_k$ on the intervals in the
   [cloud proof](physics-cloud.md). The initial bounds are at
   most six. The deflation construction gives
   $(a_{k+1},b_{k+1})=(b_k,a_k+b_k)$ as bounds, since each new
   short step concatenates one of each older step with the
   second reversed. Thus the word for $s_k$ at $p$ costs
   $O(\varphi^k)=O(1/\delta)$. Conjugate it by up to three
   powers of $g$ and their inverses to get the four basis
   vectors $s_k\zeta^{-i}$, $0\le i\le3$. These are also an
   integral basis for the scaled module, by the fifth-root
   relation and invertibility of $\zeta$. Reverse a word for
   each negative direction.
3. Choose $j$ for the class of $x$. Transport first by $u$
   then $g^j$. The latter sends $a$ within $5\delta$ of $p$.
   The other end of the intervening translation is $a+x$,
   within $2\delta$ of $p$ when $|x|\le\delta$.
   The required displacement $\Delta=a+x-g^j(a)$ belongs
   to $M$, because $u$, then $g^j$, then $u^{-1}$ has phase
   $\zeta^j$ and an endpoint in $A_j$. The star norm of this
   comparison endpoint is $O(1/\delta)$ by the affine bound.
   Hence $|\Delta|=O(\delta)$ and
   $|\Delta^\star|\le |x^\star|+O(1/\delta)$.
4. In the four integer basis coefficients of $\Delta$, the
   sum of absolute coefficients is at most a constant times
   $|\Delta|/|s_k|+|\Delta^\star|/|s_k^\star|$.
   Indeed the two embeddings on the unscaled basis form an
   invertible real map to $\mathbb C^2$. A real polynomial
   of degree at most three vanishing at both embeddings would
   vanish at their conjugates as well and is zero.
   The conjugate of $\tau$ is $-\varphi$, so the coefficient
   bound is $O(1+\delta |x^\star|)$.
   Round each coefficient from zero to its target value
   monotonically along the segment. At a simultaneous rounding
   threshold make the steps one at a time. Each rounded
   coefficient differs from its interpolated value by at most
   one, so the excursion from the segment is at most $4\delta$.
   This uses exactly the sum of the absolute coefficients in
   signed basis steps.
5. The starts and ends of these steps lie within $9\delta$ of
   $p$. Each power of $g$ increases the possible displacement
   from $p$ by at most another $\delta$. A step is a power of
   $g$, a replay of the critical translation by $s_k$, then
   the inverse power. For the inverse, read the corresponding
   forward itinerary backwards from the translated end of the
   step. Each component starts within $15\delta$ of its
   reference site, so every test passes at $R+15\delta$ by
   the isometric replay bound. Finally undo $u$ at $a+x$
   by replay from the desired endpoint $x$.
   The total length is $O(\delta^{-1}+|x^\star|)$.

The same basis-step argument, with $j=0$ and the replay of
$u$ from a start in the central patch, gives one word per
module displacement on the whole lens with both endpoints in
that patch. Its cost is $O(\epsilon^{-1}+|\Delta^\star|)$.
A prescribed bounded Penrose crop, including crossing tiles,
can therefore be embedded at a golden scale comparable to
$\epsilon$ with constants depending on the crop. The vertices
and the common directed side words have cost $O(1/\epsilon)$.
This is a reachability result for a prescribed selection.

When $N\epsilon$ exceeds a fixed constant, each affine class has
$\Theta(N^2\epsilon^2)$ endpoints in $|x|\le c_0\epsilon$, with
constants uniform in $N$ and $\epsilon$. The upper bound is the
inverse-depth packing estimate. For the lower bound use the
uniform depth bound with the star cap $N/(2C)$. In both planes
together each class is a translate of the full lattice obtained
from the four embedded basis vectors. Take its deflation basis
with physical diameter of a fundamental parallelepiped at most
$c_0\epsilon/2$ and internal diameter $O(1/\epsilon)$.
For $N\epsilon$ large the latter is at most $N/(4C)$. Cells
covering the product of the two half-radius balls have their
lattice representatives in the full product. The cell volume
is fixed because golden deflation is multiplication by a unit.
The product of the half-radius balls has volume comparable to
$N^2\epsilon^2$, giving the lower count uniformly for each translate.

At every radius the central patch contains just zero when
$2Nc_0\epsilon<|1-\zeta|$, by separation from zero. The
upper construction therefore locates the onset of nonzero sites
in the shrinking central patch at depth $\Theta(1/\epsilon)$
in each class, counting nonzero sites in $A_0$.
[Lean singleton bound](../../TDCSG/Walls/ZoomScale.lean) ·
[Uniform separation at fixed depth](walls-depth-window.md)

## Finite observations and the physical overlay

An exact breadth-first traversal at $R$ can record the smallest
positive squared excess in any test from a site of depth at most
$N-1$. Take the sign in $\mathbb Z[\varphi]$, deduplicate by
the four power-basis coordinates and expand both signed turns
whenever a test passes. In one traversal the record depths
$37$ and $153$ used sites
$(-39,-3,-22,-26)$ and $(-165,-9,-96,-110)$. They are on
opposite sides of the tangent foot at $p$. The squared gaps
are $2008-1241\varphi$ and $36032-22269\varphi$, in ratio
$\tau^6$. The Lean witness checks reachability and exit at
depth $37$. The record calculation is a separate finite test.
A further experiment can compare the rescaled first-change
depth between successive tangent scales and test whether the
earliest exits all come from the same tangent family.

Hearn's seed, extraction rule and overlay remain physical
observations to resolve. Legal traversal of a prescribed
Penrose patch does not select it from the orbit. A test of an
ordered observation needs the radius, zoom scale, placement,
orientation, depth, and extraction rule fixed before comparing
the Penrose and incompatible patches.
[Penrose crops and competing patterns](physics-single-seed.md)
