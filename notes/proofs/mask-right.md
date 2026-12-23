# Quadratic stability for right isosceles tap magnitudes

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Suppose the weights at three sites $a,b,d$ have magnitudes $u,u,\sqrt2 u$.
The phases are arbitrary and at least two sites differ. For an absolutely
summable signal $c$ on the plane, put $M\ge\sum_z |c(z)|$ and let
$\varepsilon$ bound the absolute residual at every site. Then
$$
 u |c(x)|^2\le 32(2+\sqrt2)\,\varepsilon M
$$
at every $x$. At unit mass budget, the natural exponent two is sharp.
One fixed mask at three distinct sites rules out power one.
A unit atom forces the uniform constant to be at least $1/\sqrt2$.
The optimal constant is open.
[Lean statements](../../TDCSG/Walls/MaskRight.lean)

## The weighted walk

When $u>0$, shift the residual to the longer tap and divide by a
complex scalar of modulus $u$ to obtain $R=Pc$, where
$P=X+Y-\sqrt2 I$. Here $X=\alpha T_{d-a}$, $Y=\beta T_{d-b}$,
$T_h f(x)=f(x+h)$, and both phases have modulus one.
Set
$$
 U=XY,\qquad A=-X^3Y^{-1},\qquad B=-Y^3X^{-1},\qquad
 W=(8I+A+B+2U+4U^{-1})/16.
$$
The quartic identity reads
$$
 16U(I-W) = 8U+X^4+Y^4-2U^2-4I
 = P(X+Y+\sqrt2 I)(X^2+Y^2+2I-2U).
$$
With $Q=X+Y+\sqrt2 I$ and $X^2+Y^2=XY^{-1}(U-B)$, this gives
$$
 (I-W)c=(I-B)F+(I-U)G,\qquad
 F=Y^{-2}QR/16,\qquad G=2U^{-1}QR/16-F .
$$
Thus $\|F\|_\infty\le D$ and $\|G\|_\infty\le 3D$ for
$D=(2+\sqrt2)\varepsilon/(16u)$. At least one of $A,U$ has nonzero
displacement, since $3(d-a)-(d-b)=0$ and $(d-a)+(d-b)=0$ together
force all three sites to coincide.

## Variance and the mass bound

For the average $m$ with weights $(8,1,1,2,4)/16$, the weighted
mean of $|z-m|^2$ equals the weighted mean of $|z|^2$ minus
$|m|^2$. The holding term and any moving term together contribute
at least $1/32$ times their squared distance. Commutation of
the phase translations lets the iteration retain that contribution.
For each moving step $S$ this gives
$$
 32 |W^{n+1}f(x)|^2+(n+1)|W^n(I-S)f(x)|^2
 \le 32\|f\|_\infty^2 .
$$
For a step $S$ with nonzero displacement, the
[centered primitive](../../TDCSG/Walls/MaskVarianceWalk.lean)
writes $c=(I-S)f$ with $\|f\|_\infty\le M/2$.
Consequently $(n+1)|W^n c(x)|^2\le 8 M^2$.
[Weighted variance proof](../../TDCSG/Walls/MaskRightWalk.lean)

If the departure from $W$ is a sum of two differences of functions
with uniform bounds $L_1,L_2$, each increment is bounded by
$\sqrt{32}(L_1+L_2)/\sqrt{n+1}$. Telescoping gives
$|c(x)-W^n c(x)|^2\le 128n(L_1+L_2)^2$. For $L_1+L_2>0$, choose
$n=\lfloor M/(4(L_1+L_2))\rfloor$ to get
$|c(x)|^2\le128 (L_1+L_2)M$. At $L_1+L_2=0$, the increments vanish
and the decay estimate forces $c=0$. Apply this criterion with
$L_1=D,L_2=3D$ to obtain the stated bound. The criterion allows any
four phase translations with the same averaging weights and at least
one nonzero displacement.
[Two-difference criterion](../../TDCSG/Walls/MaskRightCriterion.lean)

## Fixed-mask lower bound and scope

At $1,3,0$ choose weights $(1+i)/\sqrt2,(1-i)/\sqrt2,-\sqrt2$.
Their sum vanishes. The triangle residual is bounded by four times
the maximum adjacent difference, by telescoping across shifts one and
three. The existing finite signals for the first difference rule out
power one at unit mass. They also rule out power zero since the peak
is at most one. At three coincident sites the same phases cancel
every signal, including a unit atom.
[Lower bound](../../TDCSG/Walls/MaskRightLower.lean)

Münch's reverse Poincaré estimate concerns continuous-time heat flow on
reversible graphs with nonnegative Ollivier curvature. The argument here
uses discrete weighted variance for directed translations with
complex phases. [Münch, Theorem 2.5.1](https://arxiv.org/pdf/1907.13514#page=12)

The quadratic bound for every fixed strict triangle remains open in
Lean. For the route through the inverse honeycomb operator, one needs
to convert the inverse kernel decay at the two simple zeros into a
finite cutoff estimate with the correct multiplicity when lattice
addresses coincide. [Kenyon, Okounkov and Sheffield, Lemma 4.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p06.pdf#page=21)

The [named downstream checks](../../scripts/walls/MaskRight.lean) cover strict
triangle magnitudes, a stationary step with nontrivial phase, one repeated
site, a noncollinear finite mask, rescaling and rephasing, zero residual,
complete coincidence, the constant lower bound, a fixed linear
obstruction and the natural exponent. All checked declarations use only
`propext`, `Classical.choice` and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/walls/MaskRight.lean
```
