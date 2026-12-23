# Uniform cubic stability for three translations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $A$ be a finite set of at most three points in the plane, with complex weights
$w_t$. Write $S=\sum_{t\in A}|w_t|$. Suppose the complex signal $f$ satisfies
$$
\sum_z |f(z)|\le M,\qquad
\left|\sum_{t\in A}w_t f(z-t)\right|\le\varepsilon\quad\text{for all }z.
$$
The first sum uses counting measure. There is an absolute $C$ such that
$$
S|f(x)|^3\le C M^2\varepsilon\qquad\text{for every }x.
$$

[TriangleUniform.total](../../TDCSG/Walls/TriangleUniform.lean) proves this
in Lean. The constant precedes the choice of positions, magnitudes and phases.
The companion `bound` uses any selected $|w_t|$ in place of $S$. Summing
that version costs a factor of at most three. For the selected-tap inequality
$|w_t||f(x)|^m\le C M^{m-1}\varepsilon$, the exact uniform threshold at
three sites is $m\ge3$ by `power_iff`. Even restricting all three magnitudes
to strict triangles gives the same threshold by `strict_iff`. The lower
bound then uses positions $0,1,3$ and weights $2,-3+\eta,1$ approaching a
flat triangle. With **fixed** strict triangle magnitudes the uniform threshold
is two by [TriangleFilter](triangle-filter.md).

Write $p,q$ for the two displacements relative to the first tap. For
**independent addresses**, meaning that $(i,j)\mapsto ip+jq$ is injective on
$\mathbb Z^2$, [independent](../../TDCSG/Walls/TriangleUniformIndependent.lean)
proves $S|f(x)|^2\le C M\varepsilon$ with an absolute constant even when
all weights vary. This includes $p=1,q=\sqrt2$.

## Two widths for a strict triangle

Order the magnitudes, divide by $S$ and translate the input to the first tap.
Write $a=|u|\ge b=|v|\ge c=|w|>0$ for the normalized magnitudes. Assume
$g=b+c-a>0$, so $0<g\le c$ and $b\ge 1/4$. In this section $\varepsilon$
denotes the normalized residual. Work in the Laurent polynomial algebra of
$\mathbb Z^2$ with $P=u+vX+wY$ and the conjugate reciprocal $P^*$.
For dyadic $n$ put
$$
T_1=1,\qquad T_{2n}=T_n(1-n^2P^*PT_n),\qquad
U=1+\sqrt{nc}+n\sqrt{cg},\qquad V=1+nc .
$$
On the unit torus let $r=|P|$ and $t=T_n$. The logistic recurrence gives
$0\le t\le1$ and $0\le n^2r^2t\le1$.

[Mean estimate](../../TDCSG/Walls/TriangleUniformGrid.lean).
On a grid of $L\ge8n$ roots of unity per axis,
$$
nU\,\operatorname{avg} T_n^2\le 520\cdot16448.
$$
For each fixed $Y$, choose a grid point $X_0$ minimizing $r$. Then
$b|X-X_0|\le2r$, so a damped geometric sum of length $n$ centred at
$X_0$ controls $n^2t$. For the other axis rotate the phases so the modulus
is $|a+bX+cY|$. Take the conjugate unit pair $z,\bar z$ solving
$a^2+c^2+2ac\Re z=b^2$. For distances $x,y$ from $Y$ to these two roots,
$cxy\le4r$ and $c|z-\bar z|\ge\sqrt{cg}$. Use
$\min(x,y)^2\le xy$ and $(x+y)\min(x,y)\le2xy$ to obtain
$(U+1)\min(x,y)\le16(1+nr)$. At length $m=\lceil U\rceil\le8n$, apply
[sum_bound](../../TDCSG/Walls/TriangleMajorant.lean) with distance
$(1+nr)/m$ and value $t/4$. The sum of the two squared geometric moduli
controls $m^2t$. Multiply the bounds and average first over $X$, so its
centre can vary with $Y$. The mean squared modulus of each geometric
sum is at most its length.

[Tilted derivative](../../TDCSG/Walls/TriangleUniformSlope.lean).
Let $D_d$ multiply monomial $(i,j)$ by $j-di$. With $d=c/b$,
$$
b|D_d P|^2=c\big((b+c)^2-|vX+wY|^2\big),\qquad
|D_d P|^2\le4c(g+r).
$$
The second inequality uses $a\le r+|vX+wY|$ and $b+c\le2b$.
It gives $n|D_dP|\le2U(1+nr)$. With $d=0$ we have
$n|D_0P|=nc\le V$. In either case $|D_dP^*|=|D_dP|$.

## Finite filters

Use $H=T_n^4$, $T=T_n$ and $T'=T_{2n}$. In the algebra,
$$
T^8-(T')^8=P Q_n,\qquad
Q_n=n^2P^*T^2(T+T')(T^2+(T')^2)(T^4+(T')^4).
$$
[Differentiating the recurrence](../../TDCSG/Walls/TriangleUniformLow.lean)
multiplies $D_dT$ by $1-2n^2r^2t$ of modulus at most one. The other term
is $-n^2t^2D_d(P^*P)$. Induction gives
$|D_dT|\le n^2|D_d(P^*P)|$, so $T,T'$ both have modulus at most $t$
and derivative at most $m_0=8n^2r|D_dP|$. For the corresponding width
$W=U$ or $V$, the bounds $nrt\le1$, $n|D_dP|t\le4W$ and $m_0t\le32W$
control the product rule. [controls](../../TDCSG/Walls/TriangleUniformStep.lean)
proves
$$
|H|^2+|D_0H|^2/V^2\le3000^2t^2,\qquad
|Q_n|^2+|D_{c/b}Q_n|^2/U^2\le3000^2 n^2t^2 .
$$

Define $w_i=1+((i_2-di_1)/W)^2$ and $E_{d,W}(F)=\sum_i w_i |F_i|^2$
for polynomial coefficients $F_i$. Both supports lie in the square of
radius $36n$. [Weighted Parseval](../../TDCSG/Walls/TriangleUniformWeight.lean)
at $L=72n+1$ and the mean estimate give
$$
nU E_{0,V}(H)\le B,\qquad nU E_{c/b,U}(Q_n)\le Bn^2,
\qquad B=3000^2\cdot520\cdot16448.
$$

The same finite inequality handles both transfers. For nonnegative symmetric
$F(i,j)$,
$$
\sum_{i,j}|h_i||h_j|F(i,j)\le
\left(\sum_i w_i |h_i|^2\right)\sup_i\sum_j F(i,j)/w_j .
$$
Indeed $2|h_i||h_j|\le w_i|h_i|^2/w_j+w_j|h_j|^2/w_i$.
For any real offset $s$ and $W\ge1$ the sum of
$1/(1+((k-s)/W)^2)$ over a finite integer interval is at most $8W$.
The proof telescopes differences of $x/(W+|x|)$.

* For $Q_n$ take $F=1$. At most $73n$ first coordinates occur, each with
  reciprocal sum at most $8U$. Thus the coefficient mass is $O(n)$.
* For $H$ put $a_i=i_1p+i_2q$ and $F(i,j)=|f(x+a_i+a_j)|$. The double
  sum bounds the action of $H^2$. With $p\ne0$ each fixed second coordinate
  sees mass at most $M$ along the first. The weighted row sum is at most
  $8VM$. When addresses are independent the whole row sees at most $M$.

[Energy bounds](../../TDCSG/Walls/TriangleUniformEnergy.lean) and
[telescoping](../../TDCSG/Walls/TriangleUniformAction.lean) therefore give
$$
|f(x)|\lesssim \frac{VM}{nU}+n\varepsilon ,
$$
with $V$ replaceable by one at independent addresses. Since $V\le\sqrt n U$,
take $n=R^2$ for dyadic $R$. [ordered](../../TDCSG/Walls/TriangleUniformOrdered.lean)
balances $M/R+R^2\varepsilon$ to give the cubic estimate, including
$\varepsilon=0$. [Ordered.rescale](../../TDCSG/Walls/TriangleUniformMask.lean)
restores the factor $S$. The dominant case follows from `MaskEqual.dominant`.

## Sharp loss at a flat triangle

[angle](../../TDCSG/Walls/TriangleUniformAngle.lean) uses
$V/U\le\sqrt{c/g}$ to give
$|f(x)|^2\le A\sqrt{c/g}\,M\varepsilon$ in normalized units. At independent
addresses $U\ge1$ and $U\ge n\sqrt{cg}$ give both
$|f(x)|^2\le A M\varepsilon$ and $|f(x)|^3\le A' M\varepsilon^2/\sqrt{cg}$.

For $0<\eta\le1$ take weights $2,-3+\eta,1$ at $0,1,3$ and let
$N=\lfloor1/\sqrt\eta\rfloor$. [box_signal](../../TDCSG/Walls/MaskPowerLower.lean)
at order two has peak $N^2$, mass at most $M=5N^3$ and second difference
bounded by four. The unperturbed filter is $(2+X)(1-X)^2$ and the perturbation
costs at most $\eta N^2\le1$. Thus the residual is at most 13.
Since $1/\sqrt\eta\le2N$, `angle_lower` gives
$\sqrt{1/\eta}\,M\cdot13\le130|f(0)|^2$.
The [downstream tests](../../scripts/walls/TriangleUniform.lean) prove both
`skipped_obstruction` and the matching upper bound
$(6-\eta)|f(x)|^2\le A\sqrt{1/\eta}\,M\varepsilon$ in original units.

The conversion of the lower constant to normalized units is written here.
Dividing all taps by $S=6-\eta$ gives $c=1/S$, $g=\eta/S$ and residual
budget $13/S$. Any coefficient multiplying mass times normalized residual
must be at least $S/(130\sqrt\eta)$. This establishes the worst-case order
$\sqrt{c/g}$ as the gap closes with $c$ bounded away from zero.

## Independent addresses and limitations

For dominant $|u|\ge|v|+|w|$, [levels](../../TDCSG/Walls/TriangleUniformIndependent.lean)
selects a successor at each step whose weighted height $|u||f|$ falls
by at most $\varepsilon$. At level $n$ the indices have $i+j=n$.
If equal addresses force equal levels, these sites are distinct. Summing
the first $N$ heights gives $|u||f(x)|\le |u|M/N+N\varepsilon$.
Balancing yields $|u||f(x)|^2\le16M\varepsilon$. Independence persists
under permutation of the taps, so ordering, rescaling and the strict case
above give `independent` for every choice of weights.

The cubic theorem concerns a set of sites. If the two largest raw taps
share one site, $1,-1$ cancel exactly. A third weight $\eta$ at another
site leaves a unit atom with residual $\eta$, defeating a bound in terms
of the uncombined magnitude sum. This is `collision`. The ordered strict
theorem only needs the two largest taps at different sites.
`TriangleUniformGridTests.undersampling` exhibits a surviving exact zero
forcing linear grid growth even for equilateral magnitudes.

The constants have not been optimized. [more](../../TDCSG/Walls/TriangleUniform.lean)
iterates `MaskPower.step` to give exponent $3\cdot2^n$ at $3+n$ sites.
For four arbitrary sites these estimates leave powers four and five open.
For independent addresses, a [written lower bound](referee-report-triangle-uniform.md)
matches the squared-residual factor $1/\sqrt{cg}$ for every strict
triple. Formalizing the full family remains open. The
[displacement criterion](triangle-dependent.md) characterizes exactly
when the quadratic estimate holds uniformly in the weights.
With displacements $1,q$ and independent addresses, variable strict
weights of total magnitude at least one, and signal mass at most one,
the [independent Lean tests](../../scripts/reviews/TriangleUniformReview.lean)
give the sharp condition $m\ge2d$ for an estimate of $|f|^m$ by a
constant times $\varepsilon^d$.

For comparison, [Kenyon, Okounkov and Sheffield, Lemma 4.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p06.pdf#page=21)
treat Fourier coefficients of a reciprocal near a simple torus zero.
The Lean upper bounds use finite polynomial identities and sums.
No external asymptotic estimate is assumed.

## Public checks

[Filter and gap tests](../../scripts/walls/TriangleUniform.lean),
[grid tests](../../scripts/walls/TriangleUniformGrid.lean) and
[mask tests](../../scripts/walls/TriangleUniformMask.lean) use the public import.
All 32 axiom queries reported only `propext`, `Classical.choice` and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for name in TriangleUniform TriangleUniformGrid TriangleUniformMask; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true scripts/*/"$name.lean"
done
```
