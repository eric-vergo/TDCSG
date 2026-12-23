# Pair frequencies and diffraction of the full fivefold endpoint zoom

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Use the closed interior disks centred at −1 and 1, order five, seed zero, and
every distinct endpoint of signed words of length at most the depth. Put
$O=\mathbb Z[\zeta]$, $\zeta=\exp(2\pi i/5)$, $E=\zeta-\zeta^2$,
$M=2EO$, $\tau=\varphi-1$, and let star send $\zeta$ to $\zeta^2$.
Take $r>\sqrt{3+\varphi}$ at a left-continuity point of the established
depth body $K_r$. Let $\lambda>0$ and use the even powers $\varphi^j$
that preserve the five classes, for instance multiples of a period for
which $\varphi^j\equiv1\pmod M$. Any local limit of
$\varphi^j D_{\lfloor\lambda\varphi^j\rfloor}(r)$ contains the sites
in the five classes $A_i=\zeta^i-1+M$ with star in $\operatorname{int}W$,
and is contained in the sites with star in $W=\lambda K_r$.
Here $W$ is compact convex with zero in its interior. All choices on the
rim are allowed in the results below. Other even residue phases
multiply the five offsets by a common unit. The argument for the
preserved classes applies to those phases after multiplying the
displacement witness by the same unit and transforming the window by the
corresponding internal scaling when normalizing the classes.
[Depth body hypotheses](walls-depth-window.md#the-limiting-convex-body) ·
[Zoom hypotheses and exact large-radius decagon](walls-depth-decagon.md#golden-zoom-and-a-density-constant)

The full zoom and every similarity of a generic or one-sided four-window
Penrose vertex set have different unweighted autocorrelations and diffraction
measures. The distinction uses a pair displacement of positive frequency
whose $\varphi^4$ enlargement has zero frequency in the zoom. The Penrose
sets have a quantitative reverse bound on those two frequencies. In
particular, neither tiling edges nor the layer of any site are needed.
[Penrose windows](walls-penrose-window.md) ·
[Bounded Penrose inflation including ties](walls-golden-pair.md#keeping-inflation-inside-the-crop)

## Pair counts and their limit

Write $\Lambda_I=\{(x,x^\star):x\in I\}$ and
$V=\operatorname{covol}(\Lambda_M)$. The four vectors from the first four
powers of $\zeta$ are a real basis of the two-plane product. A real linear
combination that vanishes in both planes gives a polynomial of degree at
most three vanishing at $\zeta,\zeta^2$ and their conjugates, so it is zero.
Thus each nonzero ideal gives a full lattice. For fixed $h$, count ordered
pairs $(x,x+h)$ in the same closed physical disk per unit area. In the zoom
the limit is
$$
\gamma(h)=\frac{|W\cap(W-h^\star)|}{V}
\begin{cases}
5 & h\in EO,\ h\equiv0\pmod{2O},\\
2 & h\in EO,\ h\equiv\zeta^i+\zeta^k\pmod{2O},\ i\ne k,\\
0 & \text{otherwise}.
\end{cases}
$$
The expression means zero off $EO$ without taking a star there.
The index $[O:EO]=5$ follows by setting $\zeta=1$ in the cyclotomic
polynomial, since $E=\zeta(1-\zeta)$. In particular $EO+2O=O$ and
$EO\cap2O=M$. The map from $EO/M$ to $O/2O$ is an isomorphism. The
binary quotient consists of five binary coordinates modulo the all-ones
vector. The residues are zero, five singletons and ten unordered pairs.
For $h\in EO$, each ordered pair of classes with difference $h$ modulo
$M$ contributes one translate of $\Lambda_M$ restricted to the internal
window $W\cap(W-h^\star)$. The five equal-class pairs give zero residue,
and the two orderings of distinct roots give each pair residue. Singletons
never occur, including with every rim site admitted. The window coefficient
is strictly positive whenever the multiplicity is positive and the strict
windows overlap.

Here is a count that also gives a finite-crop bound. Take physical disk
radius $L$ centred at $c$ and let $U$ be a convex internal window in the
disk of radius $H$. Choose a nonnegative integer $n$ with
$a=\tau^n\in[L^{-1/2},\varphi L^{-1/2})$ for $L\ge1$. The golden unit
with physical size $a$ preserves every ideal lattice. Its star has size
$a^{-1}$. After multiplying, count one coset in the product of the
transformed physical region and the transformed $U$. The physical region
for both endpoints is $B_L(c)\cap B_L(c-h)$, which lies between centred
disks of radii $(L-|h|)_+$ and $L$ for $L\ge|h|$. Let $D$ bound the two
projections of every point of a fundamental cell based at zero.
Assign a translated cell to each counted lattice point. The union
lies in the product of the two $D$-offsets. It covers the product of the
strict inner $D$-erosions regardless of the selection of rim points.
This remains true for any translate of the lattice and of the crop.

For clarity, bounds for a contribution with internal area $A=|U|$ and
perimeter at most $P=2\pi H$ are
$$
\begin{split}
\frac{\pi(a(L-|h|)-D)_+^2 (a^{-2}A-Da^{-1}P)_+}{V}
&\le \#\{(x,x+h)\}\quad\text{in that class pair},\\
\#\{(x,x+h)\}
&\le\frac{\pi(aL+D)^2(a^{-2}A+Da^{-1}P+\pi D^2)}{V}.
\end{split}
$$
Use the lower bound for $L\ge |h|$. The planar outer collar has area
at most $DP+\pi D^2$, by adding edge strips and circular sectors to a
convex polygon and taking polygonal approximations. The inner collar
has area at most $DP$: the inner parallel sets are convex, have
perimeter at most that of the original set, and their area loss is the
integral of those perimeters up to distance $D$ by distance slicing.
These statements extend to a segment or point by taking limits of outer
parallel bodies. If $U$ is empty its contribution is zero. The same
bounds with $h=0$ apply to a one-window count. In particular the normalized
error is $O_{D,H,V}(L^{-1/2}+|h|/L)$ for fixed $h$ and $L\ge\max(1,|h|)$.
Either window's boundary points can be added or removed, since the two
strict conditions describe the interior of $U$ when that interior is
nonempty. A degenerate overlap contributes zero in the limit. The lattice
argument for finite unions of internal rectangles also gives the cell limit
for continuous internal weights on $W$, by uniform step approximation.

Uniform discreteness follows because all sites have bounded internal
coordinates, and the lattice has finitely many vectors with bounded
physical and internal coordinates. The same finiteness holds for all
possible pair displacements in a compact physical set. Consequently the
per-coefficient limits imply vague convergence of the finite-ball
autocorrelations. Their limit is translation bounded: with a uniform
separation, the number of partners of each first site in a translated
unit ball of displacements is uniformly bounded. Penrose has the same
convergence proof using the four layer translates of $\Lambda_{EO}$
and their own convex overlaps. Both one-sided sets are between the
strict and closed window models. Their boundary choices give the same
coefficients, and the area formula for a common shift is independent of
that shift. The limit under any centred or translated disk is the same.

There is also a limit taken directly on finite-depth photographs.
Fix a physical crop radius $0<\delta<r-\sqrt{3+\varphi}$ and put
$L_j=\delta\varphi^j$. For each $0<\epsilon<1$ the simultaneous inner and
outer bounds on the depth body sandwich the entire scaled photograph in
that crop between the models with windows $(1-\epsilon)W$ and
$(1+\epsilon)W$ for every sufficiently large $j$. The floor in the depth
is absorbed by taking a smaller slack in the depth bounds. For each fixed
displacement apply the two-window count to both sandwiches with $L=L_j$,
and then take $\epsilon$ to zero. The overlap areas converge since the
original boundaries have zero area. This yields the same coefficient
limits in the growing crops of actual depth photographs. It gives no
rate for the required depth-body slack.

## An unmarked obstruction

Set $F=\varphi^4$ and $b_j=(\zeta^2-1)\varphi^{6j}$. The arithmetic is
$\varphi^6=8\varphi+5$, $\varphi^4=3\varphi+2$, and
$\varphi=-\zeta^2-\zeta^3$. Thus $b_j$ has the pair residue
$\zeta^2+1$ and $Fb_j$ the singleton $\zeta$. Meanwhile
$b_j^\star=(\zeta^4-1)\tau^{6j}\to0$. If $W$ contains the internal
disk of radius $a_0>0$, its overlap at $b_j^\star$ contains the disk
centred at $-b_j^\star/2$ of radius $a_0-|b_j^\star|/2$ for
$|b_j^\star|<2a_0$. For these $j$,
$$
\gamma(b_j)\ge 2\pi(a_0-|b_j^\star|/2)^2/V>0,\qquad \gamma(Fb_j)=0.
$$

For any generic or one-sided Penrose model and any physical target for the
inflation translation, there is a valid translation within nine unit
edges of that target. The map $x\mapsto a+Fx$ sends even the closed
window points strictly into their original layers. Thus the same
injection works for singular ties obtained by any rule between the
strict and closed windows, whenever such a set is used as the comparator. Choose a translation within nine of $(1-F)c$
when the crop is centred at $c$. In a similarity of edge length $s$,
the crop radius increases from $L$ to at most $FL+9s$ and every oriented
displacement is multiplied by $F$. Translating, rotating, reflecting and
rescaling a valid inclusion preserves it because $F$ is real.
Divide the injection of pairs by the area of the enlarged disk and take
limits to obtain
$$
\gamma_{\mathrm P}(Fh)\ge F^{-2}\gamma_{\mathrm P}(h).
$$
This inequality concerns all displacement vectors at once. Applying it
at the zoom's own $b_j$ excludes equality of autocorrelations at every
similarity. The distinction from diffraction then follows independently
from injectivity of the Fourier transform on tempered distributions.
For Schwartz tests this follows by Gaussian regularization. The
one-dimensional Gaussian transform follows by differentiation under the
integral and integration by parts, with the value at zero given by the
Gaussian integral. Scale and multiply across the coordinates. Then
multiplying the transform of a Schwartz function by
$e^{-\pi\epsilon|k|^2}$ and applying the inverse integral convolves
the function with the Gaussian of mass one and width $\sqrt\epsilon$.
The convolution tends to the function, while dominated convergence
removes the multiplier from the inverse integral. Thus the Fourier
transform maps Schwartz space onto itself, and the dual transform is
injective.

## The diffraction measure

Use $\widehat f(k)=\int e^{-2\pi i k\cdot x} f(x)\,dx$, with the real
planar dot product. Write $v_i=(\zeta^i-1,(\zeta^i-1)^\star)$ and put
$S(k,k')=\sum_i\exp(-2\pi i (k,k')\cdot v_i)$. Then the diffraction is
$$
\widehat\gamma=
\frac{1}{V^2}\sum_{(k,k')\in\Lambda_M^*}
 |S(k,k')|^2\,|\widehat{1_W}(k')|^2\,\delta_k.
$$
The projection to $k$ is injective. For example, $\Lambda_M$ is
preserved by the physical/internal action of the golden unit, so if
$(0,k')$ were a nonzero dual element then integral powers of the dual action
would give a sequence of nonzero dual elements tending to zero, contrary
to discreteness. The same argument shows injectivity for the other
projection.

Here are details to justify the measure formula, including dense peak
locations. For real $f\in C_c^\infty(\mathbb R^2)$ let
$C_f=f*\widetilde f$ with $\widetilde f(u)=\overline{f(-u)}$. The
correlation with smooth window weight is
$V^{-1}\sum_{i,j}\sum_{(x,u)\in\Lambda_M+v_j-v_i} C_f(-u)\delta_x$.
Here $C_f$ is even because $f$ is real. The local density argument
applies to smooth weights.

Pair this sum with $\widehat g$ for a Schwartz test $g$. For each shifted
lattice apply Poisson summation in four real dimensions to
$\widehat g(x) C_f(-u)$. To see that step, periodize this Schwartz
function by the lattice, integrate over one cell to get the reciprocal
Fourier coefficients divided by $V$, and evaluate its absolutely
convergent Fourier series at the shift. At the dual point $(-k,-k')$ the
transform in the physical variable is $g(k)$ and the internal transform
is $|\widehat f(k')|^2$. The finite sum over shifts gives $|S(k,k')|^2$.
This proves the formula for smooth windows.

For real $f_n\in C_c^\infty$ supported in one fixed compact set $J$ and tending
to $1_W$ in $L^2$, the covariograms converge uniformly. This follows by
splitting the difference into two convolutions and applying
Cauchy–Schwarz to each. The support stays in $J-J$. The physical-point
sets from that internal compact set have uniformly bounded counts in
each translated unit disk, by comparing the bounded difference sets
inside the four-dimensional lattice. Thus the smooth correlations
converge as tempered distributions. To identify their Fourier limit
as the stated sum of atoms, fix a compact set $B$ in the physical
reciprocal plane and a smooth nonnegative compactly supported $g$ with
$g\ge1$ on $B$. For any real smooth $e$ supported in $J$, the smooth formula
and $|C_e|\le\|e\|_2^2$ bound
$$
\sum_{(k,k')\in\Lambda_M^*,\ k\in B}
 |S(k,k')|^2|\widehat e(k')|^2 \le C_{J,g}\|e\|_2^2.
$$
Indeed the right-hand pairing in the Poisson identity is bounded by
summing $|\widehat g(x)|$ over the physical sites with internal
coordinates in $J-J$. Apply the bound to $e=f_n-f_m$. The weighted
Fourier amplitudes converge in $\ell^2$ over all these reciprocal points.
Pointwise convergence to $\widehat{1_W}$ follows from $L^1$ convergence
on $J$. The squares therefore converge in $\ell^1$ on every such $B$,
which identifies the atomic measure on all compact tests. This also
rules out a diffuse contribution in passing from smooth weights. For
Penrose one can apply the same periodization and bound to the individual
layer windows and sum their phased amplitudes before taking squares.

The dual phase on $EO$ factors through $EO/M$. Every character of that
finite quotient occurs: any character on the four independent integral
generators of $EO$ lifts to a real linear functional on their real span,
and being trivial on $M$ puts the functional in $\Lambda_M^*$. On the five
root residues the signs have product one. There are zero, two or four
negative signs, and subtracting the zeroth root multiplies their sum by
a common sign. Squaring gives respectively $25,1,9$. Each case occurs.
A vanishing window factor would extinguish a peak in any of the three cases. Equivalently these are
the finite Fourier transform of the multiplicities $5,2,0$ in the pair
formula. The Fourier identity here gives a measure, in addition to
the formula for an individual intensity. For the centred zero peak
it gives $25|W|^2/V^2$, the square of the site density.

Each dual phase has vectors with internal coordinate arbitrarily close
to zero. In the identity phase, choose two dual vectors with independent
internal projections. Powers of the inverse dual golden scaling give
arbitrarily small internal basis vectors, so integer rounding in their
span makes the internal projection dense. Translate this dense set to
each phase. The zoom intensities normalized by the zero-peak intensity
therefore approach $1,9/25,1/25$ along the three types of such sequences.
The analogous Penrose controls have limiting ratios $1,1/4,0$. Indeed
the layers have areas $A,\varphi^2 A,\varphi^2 A,A$ for the unit pentagon
area $A$. On phase $a\in\mathbb Z/5$ their weighted phase sum at
internal coordinate zero is
$A(\omega^a+\omega^{-a})+\varphi^2 A(\omega^{2a}+\omega^{-2a})$
for $\omega=e^{2\pi i/5}$. For $a=\pm1$ this is
$-A(\varphi+2)$ and for $a=\pm2$ it is zero. The central phase sum is
$2A(\varphi+2)$. These are benchmarks for plots indexed in both planes.
The unmarked similarity obstruction uses the real-space inequality,
which needs no fitted reciprocal lattice.

## A finite estimator from unmarked coordinates

Let $H=\sup_{u\in W}|u|$, $h=b_j$, and let
$C_{L}(v,e)$ count ordered pairs with both ends in the disk of radius $L$
about the chosen centre, and displacement within $e$ of $v$. A nonzero
cyclotomic integer $q$ has $|q||q^\star|\ge1$ by its integral norm.
Consequently the zoom has no pairs in the bin about $Fh$ of radius
less than $g_F=(2H+|F^\star h^\star|)^{-1}$. The bin about $h$ of radius
less than $g_1=(2H+|h^\star|)^{-1}$ contains only the exact displacement.
For $h$ with positive coefficient, its crop count has the explicit
two-class lower bound above. For example if
$a(L-|h|)\ge4D$, $L\ge 4|h|$, and $DaP\le A/2$, the bound implies
$C_L(h,0)\ge \pi L^2 A/(4V)$: the physical inner radius is at least
$9aL/16$ and the internal lower bound is $a^{-2}A/2$ per class.
Here $A=|W\cap(W-h^\star)|$. One may use the inball lower bound for $A$,
and $P\le2\pi H$. The Penrose injection gives
$C_{FL+9s}(Fh,Fe)\ge C_L(h,e)$ for every $e\ge0$. If the first bin
contains a pair of **distinct** sites, then $s\le4(|h|+e)$ by the
unit-edge Penrose separation bound. Thus taking the outer radius
$FL+36(|h|+e)$ tests an arbitrary Penrose similarity without fitting its
scale. If every counted pair has identical endpoints, keep those pairs
where they are. They still qualify since $|Fh|\le Fe$ whenever such a
pair exists. An empty inner bin gives a trivial inequality.

Suppose the image reports every site with positional error at most $m$.
Use an inner bin of radius $e\ge2m$ at $h$ and an outer bin of radius
$e'=F(e+2m)+2m$ at $Fh$. Count inner observed pairs within radius $L$ and
outer observed pairs within
$$
L'=F(L+m)+36(|h|+e+2m)+m.
$$
A Penrose pair at observed inner displacement in the bin determines an
original pair in the bin of radius $e+2m$ and crop of radius $L+m$.
When any such pair has distinct original sites, use its scale bound
$s\le4(|h|+e+2m)$ for the entire crop. Inflation and then noise put
all the images in the outer bin and crop. If there are only self-pairs,
keep them in place as above. If sites remain distinct, this gives the same
injection of raw pair counts. Without that condition it still gives a presence implication
when $|Fh|>e'$, so the two output sites cannot coincide.
In the zoom, if $e'+2m<g_F$ then the measured outer bin is empty.
The inner count is at least the exact crop count at radius $L-m$ for
distinct observed sites, and presence also persists under the same
tolerances. Crop counts compare the two raw integers, or normalize both
by the inner disk's area. This estimator assumes a complete image.
The finite-depth sandwich gives positive inner counts and zero enlarged
counts eventually on the growing crops of actual endpoint images, with
any fixed slack in $g_F$ obtained from a slightly enlarged $H$.

An uncalibrated observer can scan the finitely many directed displacement
vectors measured in the inner crop. With positional error $m$, choose a
first bin of radius $4m$ about each measured vector. Any measured
representative of the true zoom displacement is within $2m$ of $h$, so
that bin contains all measured instances of the exact displacement. The
extra translation of the enlarged bin is at most $2Fm$, and hence the
zoom still yields positive and zero counts when $(8F+4)m<g_F$. The
Penrose inequality holds separately for each scanned vector. The
orientation, family of lattice directions and colour classes therefore
need not be supplied to this test.

The earlier two-site witness works directly on a much smaller physical
crop of radius $45|b|$ and controls the matching error at each depth
containing its contracting witness. The expanded frequency witness
certifies a positive area order of witnesses in a sufficiently large
zoom crop and gives a bin-count contrast without matching a candidate
point set. The nine-site witness and fixed-crop edit bound tolerate
arbitrary unknown moving seeds in their stated core and allow an explicit
budget of additions and deletions. The cut-and-project frequency argument
here assumes the zero-seed depth body. The previous rank obstruction
concerns bounded-cost encodings of a square grid in a single critical
orbit. The full order-five zoom and Penrose have the same cyclotomic
rank, so the pair test reads finite quotient multiplicities and window
geometry beyond rank. [Inverse-depth geometry](walls-golden-pair.md) ·
[Fixed-crop edits](walls-golden-crop.md) ·
[Critical rank bound](critical-orbit-dimension.md)

## Scope of the Lean checks

`GoldenCorrelationArithmetic` connects equality in the binary quotient to
the actual difference of two affine-class offsets modulo twice the
weight-zero translation lattice. It checks the multiplicities, the five
sign sum and its finite Fourier identity. `GoldenCorrelation` proves
eventual positivity of the area-weighted coefficient, occurrence of the
original pair with strict overlap, and the exact gap at the enlarged
displacement, including every admissible boundary choice. It also identifies
the five affine classes with the established envelope of the actual signed
depth images. `GoldenCorrelationCrop` gives the
finite-bin injection for the genuine Penrose windows and their two
one-sided limits. The asymptotic density, finite-crop error and
Poisson argument above are written proofs. In particular Lean starts from
the compact window hypothesis and does not certify the local convergence
of the endpoint zoom.
[Downstream examples and axiom checks](../../scripts/walls/GoldenCorrelation.lean)

## Reproducible controls for a paired plate

Take $r\ge25/8$ and set $\lambda$ so the endpoint window has circumradius
one and a vertex on the ray of $E^\star$. Use the closed-window
representative for the numerical panel. Compare with the unit-edge
generic shift $1/3$ and both one-sided real shifts at zero. The shift $1/3$ avoids every
tight supporting line. Each outward normal is a signed fifth root $q$.
Twice its dot product with an unshifted internal lattice site belongs
to $\mathbb Z[\varphi]$, as does the signed support number after doubling.
But $(q+\bar q)/3$ is outside that ring since $q+\bar q$ is one of
$\pm2,\pm\varphi,\pm\tau$. The script counts directed pairs at $b_0$ and $Fb_0$ in disks centred at zero.
Each triple is the site count followed by the two pair counts.

| Crop radius | Full endpoint window | Generic Penrose | Either one-sided Penrose |
|---:|---:|---:|---:|
| 16 | 59, 6, 0 | 995, 372, 451 | 996, 377, 446 |
| 32 | 213, 22, 0 | 3964, 1570, 2660 | 3956, 1567, 2696 |
| 64 | 833, 92, 0 | 15835, 6388, 12491 | 15846, 6387, 12546 |

The sided controls differ at the site $1$ even though these three
centred pair counts agree. The same script evaluates the zoom intensity
at reciprocal indices $(0,0,0,0)$, $(1,0,0,0)$ and $(1,1,1,1)$.
They give the factors $25,9,1$, with intensities approximately
$0.004318644$, $0.001061324$, and $0.000004685$.

Use both panels at the displayed units or
dilate the Penrose crop by $\sqrt{\operatorname{dens}(\mathrm P)/
\operatorname{dens}(X)}$ and mark the change in pixel scale. At the same
time divide its peak positions by that factor. Draw the finite
displacement bins separately from the reciprocal plot so the marked
vectors can be located in the real-space crop. A reciprocal plot with
$|k'|\le T$ displays a finite subset of peaks. Increase $T$ to check
which visibly strong peaks persist. For Penrose use `dual` with $E,E^\star$,
the four transformed polygons, phases at the lattice shifts $i$ on the
real axis, and divisor $\operatorname{covol}(\Lambda_{EO})$.
A common internal window shift supplies a single unimodular multiplier.
For the lattice normalization, the four columns $(\zeta^i,\zeta^{2i})$,
$0\le i<4$, have Gram matrix $(5I-J)/2$ with $J$ all ones. Their
covolume is $5\sqrt5/4$. Multiplication by $2E$ has determinant
$16|E|^2|E^\star|^2=80$, giving $V=100\sqrt5$.
The script below uses ordinary floating point for polygon tests and
intensities, and exact integer coefficient tuples for the pair tests.
In the two sided controls a tight half-plane is resolved by the sign of
its derivative. This is a model-window experiment on the specified
phase. A depth-photograph panel would separately enumerate all distinct
endpoints before normalizing, using the same displacement bins. The next
discriminating check is to compare those finite-depth pair counts with the
window predictions at a common crop and then determine how much detector
blur preserves the three reciprocal intensity levels.

```python
from cmath import exp
from itertools import product
from math import ceil, cos, pi, sin, sqrt

phi = (1 + sqrt(5)) / 2
tau = phi - 1
z = [exp(2j * pi * i / 5) for i in range(5)]
zs = [z[(2*i) % 5] for i in range(5)]
u_phi = (0, 0, -1, -1, 0)
unit = (1, 0, 0, 0, 0)
b = (-1, 0, 1, 0, 0)
w = [exp(1j * pi * (7/10 + i/5)) for i in range(10)]
dec_norm = [exp(1j * pi * (4/5 + i/5)) for i in range(10)]
pen_norm = [exp(1j * pi * (1/5 + 2*i/5)) for i in range(5)]

def dot(u, v):
    return (u * v.conjugate()).real

def canonical(a):
    return tuple(x - a[4] for x in a)

def mul(a, b):
    return canonical(tuple(sum(a[i] * b[(k-i) % 5] for i in range(5))
                           for k in range(5)))

def pp(n):
    p = unit
    for _ in range(n):
        p = mul(p, u_phi)
    return p

def shift(a, h):
    return tuple(x+y for x, y in zip(a, h))

def crop(L):
    n = 0
    while tau**(n+1) >= L**(-1/2):
        n += 1
    a = tau**n
    back = pp(n)
    H = phi + 1/3
    bounds = [ceil(2/5 * (a*L*abs(z[i]-z[4]) + H/a*abs(zs[i]-zs[4])))
              for i in range(4)]
    zoom, generic, right, left = (set() for _ in range(4))
    for t in product(*(range(-k, k+1) for k in bounds)):
        x = sum(t[i] * z[i] for i in range(4)) / a
        if abs(x) > L + 1e-10:
            continue
        u = sum(t[i] * zs[i] for i in range(4)) * a * (-1)**n
        if abs(u) > H + 1e-10:
            continue
        p = mul(t+(0,), back)
        layer = sum(p) % 5
        odd = {i for i, v in enumerate(p) if v % 2}
        if (layer == 0 and (not odd or any(odd in ({0,i}, set(range(5))-{0,i})
             for i in range(1,5))) and
             all(dot(u, q) <= cos(pi/10)+1e-10 for q in dec_norm)):
            zoom.add(p)
        if layer == 0:
            continue
        scale = (1, -phi, phi, -1)[layer-1]
        if all(dot((u+1/3)/scale, q) <= cos(pi/5)+1e-10 for q in pen_norm):
            generic.add(p)
        for side, sign in ((right, 1), (left, -1)):
            gaps = [cos(pi/5) - dot(u/scale, q) for q in pen_norm]
            if all(gap > 1e-10 or (abs(gap) <= 1e-10 and dot(sign/scale, q) < 0)
                   for gap, q in zip(gaps, pen_norm)):
                side.add(p)
    return zoom, generic, right, left

def area(poly):
    return abs(sum((q*p.conjugate()).imag for p,q in
                   zip(poly, poly[1:]+poly[:1])))/2

def transform(poly, k):
    if abs(k) < 1e-12:
        return area(poly)
    ans = 0j
    for p, q in zip(poly, poly[1:]+poly[:1]):
        edge = q-p
        t = pi*dot(k,edge)
        ans += (dot(k,-1j*edge) * exp(-1j*pi*dot(k,p+q)) *
                (sin(t)/t if abs(t)>1e-12 else 1))
    return 1j*ans/(2*pi*abs(k)**2)

def dual(v, m, ms):
    return (2/5 * sum(v[i]*(z[i]-z[4]) for i in range(4)) / m.conjugate(),
            2/5 * sum(v[i]*(zs[i]-zs[4]) for i in range(4)) / ms.conjugate())

e, es = z[1]-z[2], zs[1]-zs[2]
V = 100*sqrt(5)
fb = mul(pp(4), b)
_, _, plus, minus = crop(2)
assert unit not in plus and unit in minus
for L in (16,32,64):
    print(L, [(len(X), sum(shift(p,b) in X for p in X),
               sum(shift(p,fb) in X for p in X)) for X in crop(L)])

for v in ((0,0,0,0),(1,0,0,0),(1,1,1,1),(1,2,2,-1)):
    k, ks = dual(v, 2*e, 2*es)
    S = sum(exp(-2j*pi*(dot(k,z[i]-1)+dot(ks,zs[i]-1))) for i in range(5))
    print(v, round(abs(S)**2), round(abs(S*transform(w,ks)/V)**2, 9))
```
