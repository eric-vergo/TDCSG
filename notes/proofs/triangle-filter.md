# Sharp stability exponents for three strict triangle magnitudes

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $a,b,c$ satisfying the three strict triangle inequalities. Let $u,v,w$
be arbitrary complex numbers of these respective magnitudes, and take any
three positions $r,s,t$ in the plane. Suppose $f$ is absolutely summable
for counting measure and
$$
\sum_z|f(z)|\le M,\qquad
|u f(z-r)+v f(z-s)+w f(z-t)|\le\varepsilon\quad\text{for every }z.
$$
[TriangleFilter.bound](../../TDCSG/Walls/TriangleFilter.lean) gives a
single $K>0$ depending only on $a,b,c$. At every $x$,

* if at least two positions differ, $|f(x)|^2\le K M\varepsilon$,
* if $(i,j)\mapsto i(r-s)+j(r-t)$ is injective on $\mathbb Z^2$,
  $|f(x)|^3\le K M\varepsilon^2$.

[Uniform.mask](../../TDCSG/Walls/TriangleFilterScale.lean) applies both
bounds in finite-mask notation on three distinct sites. The first
estimate allows one repeated site. When all three coincide, suitable
phases hide even a unit atom. The second hypothesis includes collinear
shifts $1,\sqrt2$ since the relevant relations have integer coefficients.

## The exact thresholds

At $M=1$ consider $|f(x)|^m\le C\varepsilon^d$ for natural $m,d$,
allowing $C$ to depend on the powers. Two equivalences hold.

| Scope | Necessary and sufficient | Lean theorem |
|---|---|---|
| Uniform over phases and positions with at least two different sites | $m\ge 2d$ | `power_iff` |
| Any single fixed mask with injective addresses | $2m\ge 3d$ | `independent_iff` |

The first obstruction uses fixed shifts $1,2$ and one choice of phases.
The second works for **every** choice of phases at every such placement.
Sufficiency follows by taking powers of the bounds above and using
$|f(x)|\le1$. Both obstructions have finite support.

## A finite inverse at each scale

Divide all taps by $S=a+b+c$ and shift the measuring point by $r$.
For the rest of the construction write $u,v,w$ for the normalized taps,
$P=u+vX+wY$ and $P^*=\bar u+\bar v X^{-1}+\bar w Y^{-1}$. Work first
in the group algebra of $\mathbb Z^2$, where no sites have been identified.
For positive dyadic $n$ put
$$
T_1=1,\quad U_n=n^2P^*PT_n,\quad
T_{2n}=T_n(1-U_n),\qquad \Phi_n=T_n^2.
$$
On the unit torus $0\le U_1\le1$ and $U_{2n}=4U_n(1-U_n)$, hence
$T_n,U_n\in[0,1]$. The [dyadic identity](../../TDCSG/Walls/TriangleFilterDyadic.lean)
is exact in the group algebra,
$$
\Phi_n-\Phi_{2n}=Q_nP,\qquad
Q_n=n^2 P^* T_n^3(2-U_n).
$$
On the torus $|Q_n|^2=n^2 U_n T_n^5(2-U_n)^2\le4n^2\Phi_n$.
Bounding each product's support by the sum of the radii gives square
radii $2n-2$ for $T_n$, $4n$ for $\Phi_n$ and $8n$ for $Q_n$.

On the product of two grids of $L=16n+1$ roots of unity,
[finite orthogonality](../../TDCSG/Walls/TriangleFilterGrid.lean)
recovers every coefficient in these squares without overlap. In
particular the squared norm of the coefficient vector equals the grid
average of the squared modulus. For $|z|\le1$ the average of
$|\sum_{k<n}(zX)^k|^2$ on one grid is at most $n$.

Rotate the two variables and multiply by a common phase to reduce
$|P|$ to the positive-coefficient case. The [two geometric sums](triangle-majorant.md)
in each variable bound $n^2T_n$ with constants $A,B$ respectively.
The rotations change the coefficients of the geometric sums by phases,
so the same grid estimate holds. Multiplying the two bounds and averaging
over the product grid gives
$$
\operatorname{avg}\Phi_n\le D/n^2,\qquad D=4AB.
$$
[Coefficient recovery and Parseval](../../TDCSG/Walls/TriangleFilterEstimates.lean)
now bound every coefficient of $\Phi_n$ by $D/n^2$ and the sum of squared
coefficient moduli of $Q_n$ by $4D$. By Cauchy–Schwarz the coefficient
mass of $Q_n$ is at most $(16n+1)2\sqrt D\le17(D+1)n$.

For comparison, [Kenyon, Okounkov and Sheffield, Lemma 4.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p06.pdf#page=21)
give asymptotics for the Fourier coefficients of a reciprocal with a
simple torus zero. Here the inverse increments and the remainder are
finite polynomials, including at both zeros. The estimates use no
asymptotic integral.

## Counting repeated addresses

[Act on the signal](../../TDCSG/Walls/TriangleFilterAction.lean) by
translating a monomial $X^iY^j$ through $ip+jq$ with $p=r-s$, $q=r-t$.
The error from the inverse increments below scale $N$ is bounded by
$17(D+1)N\varepsilon/S$ since the sum of the dyadic lengths is $N-1$.
If one shift is nonzero, each line parallel to its coordinate axis in
the remainder square sees at most mass $M$. There are $8N+1$ such lines.
If the address map is injective, the entire square sees at most $M$.
Consequently, for $e=1,2$ in the respective cases,
$$
|f(x)|\le C(M/N^e+N\varepsilon/S),\qquad C=17(D+1).
$$
[Balancing](../../TDCSG/Walls/TriangleBalance.lean) yields the constant
$(2C)^e 2^{e+1}(C+1)/S^e$ for each case. The theorem gives existence of
a common constant. These proof constants are not claimed optimal.

## Finite tents

[TriangleFilterLower](../../TDCSG/Walls/TriangleFilterLower.lean)
chooses phases $\alpha,\beta$ of modulus one with
$u+v\alpha+w\beta=0$ for the original taps. At independent addresses set
$$
f(ip+jq)=\alpha^i\beta^j\max(0,n-|i|-|j|)
$$
and put $f=0$ elsewhere. Each coordinate step changes the real height by
at most one. The phase identity cancels the common height, leaving residual
at most $b+c$. The peak is $n$ and the mass is at most $n(2n+1)^2$.
For the line example choose $u+v+w=0$ and use heights
$\max(0,n-|i|)$ on the integers with zero extension. The residual is at
most $b+2c$ and the mass is at most $n(2n+1)$.

Dividing by $3^e n^{e+1}$ for $n\ge1$ gives unit mass budget, peak
$1/(3^e n^e)$ and residual bounded by a constant times $1/n^{e+1}$.
Whenever $em<(e+1)d$ a sufficiently large integer $n$ defeats each
proposed constant.

## Scope and checks

The separated roots used by the geometric estimates coalesce at a flat
triangle. [Varying the middle magnitude](../../TDCSG/Walls/MaskThreeSharp.lean)
already rules out a uniform quadratic estimate for shifts $1,3$. A next
test is a uniform cubic estimate $S|f(x)|^3\le C M^2\varepsilon$ through
degeneracy. Another is the optimal dependence on the angle gap.

[Public checks](../../scripts/walls/TriangleFilter.lean) cover unequal sides
$2,3,4$, a repeated site, complete coincidence, a three-point finite mask,
rational and irrational collinear shifts, nonreal phases, exact recovery,
and both thresholds. The reported axioms are `propext`, `Classical.choice`
and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/walls/TriangleFilter.lean
```
