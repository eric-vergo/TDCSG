# Common words at unequal radii

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[`denseRange_forwardWord_logistic_of_irrationalAccess`](../../TDCSG/Smoothing/SigmoidSweepDensity.lean)
gives joint forward density for any distinct finite tuple. The left profile
is continuous and injective on positive radii. The right profile is

$$
g(d)=\frac{s}{n[1+\exp((d^2-R^2)/h)]},\qquad s,h\ne0,\quad n>0.
$$

`IrrationalAccess` requires that each single seed has a forward word to a
point with an irrational turn at a center different from the point. Either
center can supply this turn. The theorem permits collisions in the target
tuple. It gives a single common approximating word for the whole tuple.

## Which weighted readings are constant

For a left sweep $e^{iv_jt}z_j$ with distinct starting points, consider the
coordinates with $v_jz_j\ne0$. Assume equal starting radii have equal signed
speeds. A weighted sum of their right readings is locally constant only if
each unpaired coefficient is zero and each centered antipodal pair has
equal coefficients. Centered means $z_l=-z_j$ and $|z_j|^2+1=R^2$.
These pairs contribute constants because their two readings sum to $s/n$.
The [Lean results](../../TDCSG/Smoothing/SigmoidSweepAnalytic.lean) are
`SigmoidSweep.coeff_eq_zero` and `SigmoidSweep.antipodal_coeff`.

Set $u_j=|v_j|$, and take $p_j=z_j/h$ for $v_j>0$ and $p_j=\bar z_j/h$
for $v_j<0$. With $A_j=(|z_j|^2+1-R^2)/h$, the complex denominators are
$1+\exp(A_j-W_j(w))$, where

$$
W_j(w)=p_j e^{iu_jw}+\bar p_j e^{-iu_jw}.
$$

Multiplying by the product of denominators extends the local identity by
the identity theorem. On $w=x+iy$ the real part of $W_j$ is
$C_j(x)(e^{u_jy}+e^{-u_jy})$ with $C_j(x)=\Re(p_j e^{iu_j x})$. Choose $x$
so that all relevant projections are nonzero and the slowest equal-speed
coordinates have distinct projection magnitudes unless their $p_j$ differ
by a sign. The excluded conditions are zeros of finitely many nonzero
sinusoids. For equal speeds, an opposite normalized point implies an
opposite original point because their radii and signed speeds agree.

Each reciprocal denominator tends to zero or one. After subtracting the
limit, the slowest term is selected by the smallest $u_j$ among nonzero
coefficients and then by the smallest $|C_j(x)|$. Divide the remaining
sum by its decaying complex exponential. Every faster term tends to zero.
A single slowest term would force a zero coefficient. An antipodal pair
instead gives one of $a_j e^{A_j}=a_l e^{-A_j}$ and
$a_j e^{-A_j}=a_l e^{A_j}$. The line at $x+\pi/u_j$ reverses the signs of the
slowest projections while retaining their magnitudes. Choose the original
line so all faster projections are nonzero on both lines. The two equations
then force $A_j=0$ and $a_j=a_l$. Remove this constant pair and repeat on
the remaining coefficients. Subtraction of one complementary reading also
recovers the coefficient equality for any specified centered pair.

## Freeing coordinates

`SigmoidSweep.exists_sweep_of_irrational` uses a rational linear functional
on turns that vanishes on one and sends the selected irrational turn to
one. The resulting speeds annihilate the integer relations in the forward
torus closure. Equal radii give equal speeds, which preserves distinctness
throughout the sweep. A right-side irrational turn gives a right angular
curve. The left turn of its selected point varies on every arc, and a dense
set avoids all rational levels and the value of the left profile at zero.
[Angular sweep and right-to-left access](../../TDCSG/Smoothing/SigmoidSweepFibre.lean)

At a vertical position of the selected point, the local identity theorem
gives a right rotation of it alone or opposite right rotations of its
centered partner. In the second case the pair consists of conjugates. The
existing pair release uses their varying common radius to free one right
rotation. A positive right circle in that coordinate transfers circles
between the two centers with the other coordinates fixed. The closed set
of points admitting both circles fills the plane. This gives
`SigmoidSweep.exists_fibre_of_left_irrational`.
[Right motion](../../TDCSG/Smoothing/SigmoidSweep.lean) · [Fibre propagation](../../TDCSG/Smoothing/SigmoidSweepFibre.lean)

For the finite induction, record the configurations that belong to the
closed invariant set for every value of the already freed coordinates.
This condition defines another closed invariant set because each twist is
surjective. Use irrational access there to add one coordinate. This proof
keeps a distinct witness at every step and gives the entire product at the
end. [Joint density](../../TDCSG/Smoothing/SigmoidSweepDensity.lean)

## Checks and scope

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean -DautoImplicit=false scripts/smoothing/SigmoidSweep.lean
```

The downstream checks use $(i,-i,2)$ at the centered threshold $R=\sqrt2$.
They verify the local coefficient test with speeds $(1,1,-2)$ and an entire
coordinate plane in the forward closure for $f(r)=\sqrt2r$. Conjugates with
opposite speeds at the same radius give a counterexample to dropping the
speed condition. The axiom checks report `propext`, `Classical.choice` and
`Quot.sound`. [Lean checks](../../scripts/smoothing/SigmoidSweep.lean)

The local identity and coordinate-release theorems require no arithmetic
access hypothesis. The joint-density theorem uses `IrrationalAccess`.
[An eight-reading test](smoothing-sigmoid-access.md) establishes this
condition when the left turns have magnitude strictly between zero
and half a turn at positive radii, $|s|=1$ and $n\ge2$. It works for
every nonzero width by real six-exponentials irrationality.
Meromorphic identifiability results for affine inputs to tanh
provide related background for the local identity. [Waldschmidt](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SixExponentialsIrrationality.pdf) · [Vlačić and Bölcskei](https://arxiv.org/abs/2006.11727)
