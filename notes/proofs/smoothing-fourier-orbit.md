# Finite orbits of endpoint-normalized Fourier twists

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Independent review](referee-report-fourier-matching.md) · [Physical lifts and shortest words](smoothing-square-lift.md) · [Quantum code on the squares](walls-matching-code.md)

The two generators rotate about $0,1$. The angle in revolutions is the signed profile value, with the signs chosen independently. A forward orbit uses the two generators and the empty word. On a finite forward orbit the generators restrict to permutations because each radial twist is injective. For physical centers at distance $d>0$, normalize the transition radii by $d$ and the widths by $d^2$.

Lean proves the profile identities, the common fixed points, and all the witnesses below for the actual radial twists. Completeness of the list, the polynomial density result and the arbitrary bandwidth bounds are written proofs. [Radial twist definitions](../../TDCSG/Smoothing/Basic.lean)

## The two-harmonic system and its exact witnesses

Let $a=R^2$, $h>0$, $s=1/(1+e^{(r^2-a)/h})$, and $x=2s-1$. The profile is $\pm P(x)/n$, where
$$
P(x)=\tfrac12+\tfrac32 x-x^3,\qquad
v=\tfrac{\sqrt3-1}{2},\qquad c=\log(1+2\sqrt3/3).
$$
The formal endpoints satisfy $P(-1)=0$ and $P(1)=1$. Finite logistic coordinates lie in $(-1,1)$. There the unique levels zero and one are at $-v,v$, respectively, by
$$
P(x)-1=(1-x)(x-v)(x+1+v),\qquad P(-x)=1-P(x).
$$
The signed log odds $b=(a-r^2)/h$ give $x=(e^b-1)/(e^b+1)$, so the two levels occur at $b=-c,c$. On $[0,v]$ the cubic is strictly increasing by $P'(x)=3/2-3x^2$. For $v<x<1$ the displayed factorization gives $P(x)>1$. Thus each level in $(1/2,1]$ has unique positive finite log odds. Write $b_3\in(0,c)$ for level $3/4$ and $b_4=c$ for level one.

For $n\ge3$ the absolute turn is below $1/2$, so the fixed set of each generator consists of its center and the circle of squared radius $F=a+hc$. A common fixed point is either center when $F=1$, or a point with
$$
\operatorname{Re}z=1/2,\qquad(\operatorname{Im}z)^2=F-1/4.
$$
The two circles contribute zero, one or two intersections according as $F<1/4$, $F=1/4$ or $F>1/4$. At $F=1$ add both centers to the two intersections. These are precisely the singleton forward orbits. [Lean profile and fixed point proofs](../../TDCSG/Smoothing/FourierOrbitProfile.lean)

| Sites | Order | $R^2$ | Width | Exact geometry |
| --- | ---: | ---: | ---: | --- |
| 3 | 3 | $2$ | $1/c$ | $1,-1/2\pm i\sqrt3/2$, or their images under $z\mapsto1-z$ |
| 4 | 3 | $5/2$ | $3/(2c)$ | $-1,2,1/2\pm i\sqrt3/2$ |
| 5 | 3 | $1$ | $3/(4c)$ | $1/2,-1/4\pm i\sqrt3/4,5/4\pm i\sqrt3/4$ |
| 6 | $3,4$ | $1/2+h b_n$ | $2/(c+b_n)$ | $\{-1/2,1/2,3/2\}\times\{-1/2,1/2\}$ in real and imaginary coordinates |

The active triangles have squared radii $1,1,1/4$, respectively. Their other positive squared radii are $3,4,7/4$, respectively, equal to $F$. At the first triangle one vertex is the opposite center. The squares have active squared radius $1/2$ and other squared radius $F=5/2$. They give the same signed quarter turns at either order. The polygon cycles meet and cover all sites in the four-, five- and six-site examples. In the three-site example a single cycle covers the sites.

Lean checks both centers, both signs and every starting site in rational coordinates. The imaginary coordinate is scaled by $\sqrt3$ for triangles and by $1$ for squares. The chart proof proves the computed steps agree with the actual twists on the complex plane, then transfers forward reachability. Cardinality follows from injective coordinates. [Lean orbit proofs](../../TDCSG/Smoothing/FourierOrbit.lean)

## Checking the examples and the square lift

The experiment starts at concrete positive widths and checks the five orbit realizations and a singleton through the public theorem statements. Its rational output lists each site, both squared distances and the two positive endpoints. Reproduce the examples after building the targeted module.

    lake build TDCSG.Smoothing.FourierOrbit
    lake env lean scripts/smoothing/FourierOrbit.lean

For the square chart Lean identifies the actual generator permutation and the angle on every input. The signed turns are $0$ at fixed sites and $\pm 1/4$ at active ones. Consequently the continuous half-angle phases are $1$ and $e^{\pm\pi i/4}$ at both order-three and order-four parameters. Using the chart's one-based labels, the positive generators are $A=(1\,2\,3\,4)$ and $B=(2\,1\,5\,6)$. The script kernel checks the phases of $H T$ and $T^2 H$ for $T=AB$, $H=A^2 B A^{-2}$ and finds a common permutation with phase exponent vectors $(2,2,2,1,4,1)$ and $(2,4,2,3,4,5)$, modulo eight.

The compiled exact enumeration gives 120 planar permutations, 122880 lifted permutations, and 1024 kernel elements. Every kernel vector has even entries of total zero modulo eight, and the scalar exponents are zero and four. The congruences allow exactly $4^5=1024$ vectors, so the enumeration checks equality with the proposed kernel. This is an executable calculation, while the identification of the generated planar group with $\mathrm{PGL}_2(\mathbb F_5)$ is a separate written argument in the research map. [Lean examples and enumeration](../../scripts/smoothing/FourierOrbit.lean)

## The real logarithm obstruction

Suppose $\lambda$ is real algebraic and irrational, $t\ne0$ is real, and both $e^t$ and $e^{\lambda t}$ are algebraic. The determinant argument below rules this out. This is the real case of Gelfond–Schneider. For context on interpolation determinants, see [Laurent, pp. 471–472](https://publi.math.unideb.hu/paper/599/download/10_5486_PMD_2000_2310.pdf#page=15).

For integer $n\ge2$, set $D=n^4$ and take the $D$ distinct real nodes $x=i+j\lambda$, $0\le i,j<n^2$. The columns of a $D\times D$ matrix are evaluations of $x^k e^{atx}$, with $0\le a<n$, $0\le k<n^3$. Its determinant $\Delta$ is nonzero. In fact a nonzero exponential polynomial $\sum_\nu P_\nu(x)e^{\mu_\nu x}$ with distinct real $\mu_\nu$ and nonzero real $P_\nu$ has at most $\sum_\nu(\deg P_\nu+1)-1$ distinct real zeros. For one term use the polynomial root bound. For more terms divide by one exponential and differentiate $\deg P_\nu+1$ times to remove that term. Each remaining polynomial has its original degree since its leading coefficient is multiplied by a nonzero power of the frequency difference. Rolle's theorem and induction give the bound. A singular real matrix would give a nontrivial real combination with $D$ distinct zeros.

Fix $K=\mathbb Q(\lambda,e^t,e^{\lambda t})$ and choose an integer $B\ge1$ making $B\lambda,Be^t,Be^{\lambda t}$ algebraic integers. At each row an entry is $(i+j\lambda)^k(e^t)^{ai}(e^{\lambda t})^{aj}$. Multiplying it by $B^{3n^3}$ makes it integral, since $k+ai+aj<3n^3$. Under every embedding the scaled entries have modulus at most $\exp(C n^3\log n)$. The conjugates of $x$ are $O(n^2)$, and the remaining factors come from two fixed algebraic numbers raised to powers below $n^3$. The norm of the scaled determinant is a nonzero integer. Bound its factors at all other embeddings using Leibniz, and undo the scaling at the given embedding to obtain
$$
\log|\Delta|\ge -C' Dn^3\log n .
$$

For an upper bound truncate each exponential just before degree $L=\lfloor D/2\rfloor$. Each new column evaluates a polynomial of degree at most $L+n^3-2$, so together they have rank at most $3D/4$ for large $n$. At the real nodes the exponential arguments are bounded by $C_0 n^3$. Including the factor $x^k$, each entrywise Taylor error is at most
$$
\exp(C_1 n^3\log n)\frac{(C_0n^3)^L}{L!}\le\exp(-c_1D\log n).
$$
Use $\log L!\ge L\log L-L$ and $L\asymp n^4$. Both the original and truncated entries are bounded by $\exp(C_2n^3\log n)$. Multilinearity requires at least $D/4$ error columns in each surviving determinant. The at most $2^D$ choices and the Leibniz factor $D!$ contribute $O(D\log D)$ to the logarithm. The errors contribute at most $-c_1D^2\log n/4$, compared with at most $C_2Dn^3\log n$ from ordinary entries. This yields $\log|\Delta|\le-c_2D^2\log n$ for large $n$, a contradiction.

Equivalently, an algebraic ratio of two nonzero real logarithms of positive algebraic numbers must be rational.

## Polygon obstruction and density

Consider any two fixed nonconstant real algebraic polynomials evaluated at squared-radius logistic activations, with independent radii, positive widths and signs. A noncentral rational turn of order $m\ge7$ generates a regular polygon by positive powers. Write its vertices in generator order as $\xi^j z$ about zero, with primitive $m$th root $\xi$. The opposite squared distances satisfy
$$
s_j=1+|z|^2-2\operatorname{Re}(\xi^jz),\qquad
D_{j-1}+D_{j+1}=(\xi+\xi^{-1})D_j,\quad D_j=s_{j+1}-s_j .
$$
If four consecutive sites have rational noncentral opposite turns, their four logistic odds are algebraic. Indeed the activation solves the nonconstant algebraic polynomial equation obtained by subtracting the rational value, and its odds are $(1-s)/s$ for activation $s$. Odds ratios and products give algebraicity of both $e^{D_j/h}$ and $e^{(D_{j-1}+D_{j+1})/h}$ for the opposite width $h$. If $D_j\ne0$, the logarithm obstruction applies. A rational trace $\xi+\xi^{-1}$ is an algebraic integer in $[-2,2]$, and solving the corresponding quadratic for each of these integers gives only orders $1,2,3,4,6$.

To obtain the four sites, inspect indices zero through four. If none is the opposite center, the two candidate middle differences cannot both vanish. Three points on the polygon's circle cannot have the same squared distance from the opposite center. If the opposite center is at $j\le3$, take the four sites immediately following it. Their middle difference compares steps two and three from the center hit. Equality would give $\xi^2=\xi^{\pm3}$, forcing $m$ to divide one or five. If the center is at index four, use indices $3,2,1,0$ in reverse. For $m=7$ an index equal to seven repeats the seed. Thus an irrational opposite turn is accessible within $\min(m-1,7)$ applications of the moving generator.

The seven-application bound is sharp for general polynomials. Take $R_L^2=1$, $R_R^2=2$, $h=\sqrt2/\log 2$, $P_L(s)=1/8+(s-1/2)/16$, and $P_R(s)=(s-1/3)(s-1/2)(s-2/3)/8$. At the unit octagon about zero the left turn is $1/8$. Index its vertices by $z_j=e^{2\pi i j/8}$ and start at index $-3$. Through six left moves the nonzero opposite squared distances are $2-\sqrt2,2,2+\sqrt2$, giving odds $1/2,1,2$ and a zero right turn. At the center hit the right twist fixes the point as well. The seventh left move reaches index four with opposite squared distance four and odds $2^{\sqrt2}$. The logarithm obstruction makes those odds transcendental, so polynomial inversion makes the right turn irrational there. This example concerns general polynomials.

At a noncentral irrational turn, positive powers give a full positive-radius circle in the closure. On any nonconcentric circle the points with rational turn about the selected center are countable, since polynomial inversion gives finitely many radii per rational value and finitely many intersections for each radius. For the remaining dense set of points, irrational recurrence realizes every rotation about that center in the closure. Continuity extends the result to the whole circle. Consequently the set of centers of contained circles of the positive radius just obtained is invariant under all rotations about both centers. The composition of the two half turns translates by a vector of length two, and conjugating by rotations gives every translation of length two. Sums of two such vectors fill the closed disk of radius four. Finite sums give every translation, so the orbit closure fills the plane.

If an orbit never reaches a noncentral irrational turn, every noncentral turn in it has order at most six. Polynomial boundedness gives finitely many such rational turns and polynomial inversion gives finitely many radii on each side. The orbit lies among the centers and the pairwise intersections of the two finite circle families. In particular every infinite orbit is dense and there are finitely many exceptional sites at each fixed pair of profiles.

## Width and radius restrictions

Assume common $R,h$ but allow different polynomials. For a moving polygon of order $m$ and squared radius $A$, the centroid gives $\sum_j s_j=m(A+1)$. Let $e$ count opposite center hits. It is zero or one, and $A=1$ if $e=1$. Hence
$$
\prod_{s_j>0}\exp((s_j-A)/h)=\exp((m+e)/h).
$$
If all noncentral turns are rational, every factor is an algebraic odds ratio. Thus a transcendental $\exp(1/h)$ guarantees density of every nonfixed orbit. The widths excluded by this test are at most countable.

For a finite nonsingleton orbit each factor lies in a finite list of ratios of positive odds from rational turns of order at most six. Positive $(m+e)$th roots of their products give a finite candidate list for $\exp(1/h)$ independently of $R$. With least and greatest odds $u_-,u_+$ in the combined lists, each candidate realized by an orbit satisfies $1<\exp(1/h)\le u_+/u_-$. This excludes all sufficiently small widths uniformly in the common radius for fixed polynomials. The candidate list can include extra widths.

When noncentral half-turns are excluded, each surviving width allows only finitely many $R$. A center hit fixes $R^2=1-h\log u_L$. Otherwise two successive sites satisfy
$$
2\operatorname{Re}(\xi^j z)=1-h\log(u_{R,j}/u_L),\qquad j=0,1.
$$
The projections determine $z$ since $\operatorname{Im}\xi\ne0$, and then $R^2=|z|^2-h\log u_L$. For independent widths and transition radii at separation $d$, the corresponding centroid relation is
$$
m(d^2+R_L^2-R_R^2)+eR_R^2
=h_R\sum_{s_j>0}\log u_{R,j}-mh_L\log u_L.
$$
For fixed polynomials it supplies finitely many necessary affine conditions. For a shared radius and prescribed positive width ratio it restricts the widths to a finite list, substituting $A=d^2$ in the center-hit case.

Order five is impossible for finite orbits at common $R,h$. Without a center hit the five sites give four consecutive sites with nonzero middle difference, so the trace gives the contradiction. With a center hit the centroid equation makes $e^{1/h}$ algebraic. The geometrically adjacent vertex has squared distance $2-2\cos(2\pi/5)$ from the opposite center. The ratio of its odds to those of the active radius is $e^{(1-2\cos(2\pi/5))/h}$. This is also algebraic, contradicting the logarithm obstruction.

## Exhaustion at equal order for the first two harmonics

The extrema of the cubic on $[-1,1]$ give $1/2-\sqrt2/2\le P\le1/2+\sqrt2/2$. For $n\ge3$ there is no half-turn, and the negative overshoot before orientation cannot produce a nonzero turn of order at most six. At a moving site on a finite orbit the only possibilities are periods $m=3,4,6$ and absolute turn $1/m$. No other reduced numerator for these denominators is strictly between zero and $m/2$. The relevant levels are $P=n/m$. The upper bound excludes triangles unless $n=3$ and squares unless $n=3,4$. For $3\le n\le 6$ every available level lies in $(0,1]$. The branch for $P\le1/2$ follows by $P(-x)=1-P(x)$. These active radii are unique when they exist and increase with period because the finite branch is strictly increasing in $x$ while $x$ decreases with radius.

At $n=7$ the only remaining possibility is a hexagon. Its level $7/6$ lies strictly between one and the maximum of the cubic, so there are two possible logistic coordinates. For $n\ge8$ even the hexagon level exceeds the maximum.

If a hexagon occurs, take one of largest radius in the finite orbit. By the preceding cases this is a largest active radius among all the polygons present. At least three vertices lie in the closed half-plane facing away from the other center. Their opposite radii are strictly larger than the largest active radius. The three vertices would have to lie on the opposite fixed circle, impossible since it intersects their polygon's circle at most twice.

If only triangles occur, let $A$ be their common radius, with $A^2=R^2-hc$. A left vertex is either also active on the right, giving real part $1/2$, or fixed away from the right center, giving real part $(1+A^2-F)/2$, or equal to the right center itself. A center hit requires $A=1$ and forces $F=3$ by the other vertices. Otherwise there must be two distinct real parts. The two vertices with equal real part are conjugates, hence the third is real by the centroid. If the real vertex is shared, it equals $1/2$ and gives $A=1/2$, $F=7/4$. If the pair is shared, the real vertex equals $-1$ and gives $A=1$, $F=4$. In both shared cases the opposite triangle follows by reflection in $\operatorname{Re}z=1/2$. Solving for $R^2$ and $hc$ gives the first three rows of the table.

If a square occurs it has the largest active radius. Two or more vertices face away and must lie on the opposite fixed circle. Exactly two do, so their equal real part is negative, since a vertex with zero real part would give at least three on the closed half-plane. The square has vertices $(\pm u,\pm u)$ with $u>0$, and $F=2u^2+2u+1$. The nearer pair are nonreal and off the fixed circle. They turn on the right at squared radius $b^2=2u^2-2u+1\le2u^2$, so $u\ge1/2$. Equality gives the six-site case.

For $u>1/2$ the nearer pair must generate right triangles of radius $b$. The real parts in such a triangle are among $1/2,u,2u+1/2$, respectively from the left triangle, square and fixed circle. Real part zero is additionally possible at the left center, requiring $b=1$, hence $u=1$. The three real parts sum to three. A fixed-circle vertex requires $F\le(1+b)^2$, hence $4u-1\le2b$ and $u^2\le3/8$. In that range no center is hit. Two such vertices already exceed three, while one and two others give at most $4u+1/2<3$. Without such a vertex, $u\le1$ is impossible since all three real parts are at most one and they cannot all equal one. For $u>1$ the only real parts are $u,1/2$. Repetition forces a conjugate pair and a real third vertex. Since a vertex is $u+iu$, the pair must have real part $u$. Thus $2u+1/2=3$ gives $u=5/4$. The real vertex $1/2$ would require $b=1/2$, whereas the formula gives $b^2=13/8$. This excludes the mixed triangle-square case.

Together with the polygon obstruction this exhausts the nonsingleton finite orbits at common $n\ge3,R,h$. Every other nonsingleton orbit is dense.

## Bandwidth and scope

For the first $N$ odd harmonics write $x=\sin t$, $|t|\le\pi/2$, and use
$$
S_N(t)=\sum_{j<N}\frac{\sin((2j+1)t)}{2j+1},\quad
A_N=S_N(\pi/2),\quad P_N(x)=\tfrac12+S_N(t)/(2A_N).
$$
Each summand is a polynomial in $x$ by expanding $(\cos t+i\sin t)^{2j+1}$ and using $\cos^2t=1-x^2$ in its imaginary part. This gives $P_1=(1+x)/2$ and $P_2=P$. On $0<t\le\pi/2$ the derivative is $S_N'(t)=\sin(2Nt)/(2\sin t)$. Since the denominator increases, consecutive alternating lobes have decreasing absolute integrals. Thus $S_N$ is nonnegative on this half and never exceeds its first peak. The peak is $\int_0^\pi \sin u/(4N\sin(u/(2N)))\,du$, decreasing with $N$ by monotonicity of $\sin v/v$ on the relevant interval. For $N\ge2$ use $S_2(\pi/4)=2\sqrt2/3$ and $A_N\ge A_2=2/3$ to get $|P_N|\le(1+\sqrt2)/2$. For $N\ge3$ use $A_N\ge A_4=76/105$ to get $|P_N|<7/6$. The lower bounds on $A_N$ follow by pairing the terms of the alternating odd harmonic sum.

The nonzero turns have magnitude below $1/6$ when each order is at least seven and no order-seven generator uses bandwidth two, in particular when both orders are at least eight. Lean also proves directly for the two-harmonic profile that at order at least eight a nonzero turn has no period at most six. The polygon argument leaves common fixed singletons and dense orbits only, including for independent radii, widths and bandwidths. The equal-order finite-orbit list uses the same radius and width at both centers. The polynomial proof assumes fixed finite bandwidth, positive widths and unclipped profiles. Clipping can create intervals of constant turn, which invalidate the polynomial inversion and finite-level arguments. The width restrictions for fixed profiles give no uniform claim when bandwidth grows as width decreases.
