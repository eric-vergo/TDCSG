# Common words for points on one circle

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A single forward word can move any finite ordered list of distinct points
on the same positive circle about zero arbitrarily close to any ordered
targets in the plane. The left turn profile $f$ is continuous on $\mathbb R$
and injective on positive radii, and its value at the starting radius $r$
is irrational. The right twist about one uses

$$
g(d)=\frac{s}{n(1+\exp((d^2-R^2)/h))},
\qquad s,h\ne0,\quad n\in\mathbb N,\quad n>0.
$$

The result includes the starting point $1$ and any number of antipodal
pairs. See [`denseRange_forwardWord_logistic_on_circle`](../../TDCSG/Smoothing/SigmoidPoles.lean)
in `TDCSG.Smoothing`. All steps below are Lean theorems. The auxiliary
results are in the namespace `SigmoidPoles`.

## One common left rotation

Write $z_j=r e^{i\theta_j}$. Irrationality gives every common left
rotation $e^{it}z_j$ in the forward orbit closure. The right turns there
are $s/(n D_j(t))$, where

$$
D_j(t)=1+\exp(A-B\cos(t+\theta_j)),\qquad
A=\frac{r^2+1-R^2}{h},\qquad B=\frac{2r}{h}.
$$

For a fixed index $i$, take complex $w$ with
$\cos(w+\theta_i)=(A-(2k+1)\pi i)/B$. Then $D_i(w)=0$.
The identity $\sin^2+\cos^2=1$ forces
$|\Re\sin(w+\theta_i)|$ to grow without bound as $k$ increases.
A simultaneous zero at angle difference $\delta$ requires

$$
(A/B)\cos\delta-\Re\sin(w+\theta_i)\sin\delta=A/B.
$$

For finitely many distinct phases we can avoid every other zero unless
$A=0$ and an opposite phase occurs. Multiply a local constant relation
among reciprocal denominators by their product. Both sides are entire,
so the identity theorem extends equality from a real interval. Evaluating
at the exclusive zero forces its coefficient to vanish.
See [`exists_exclusive_zero`, `coeff_eq_zero` and `independent`](../../TDCSG/Smoothing/SigmoidPolesAnalytic.lean).

With $A\ne0$ or no antipodal pair,
[`dense_free_angles`](../../TDCSG/Smoothing/SigmoidPolesRight.lean)
gives a dense set of common angles avoiding the right center and every
nontrivial integer relation modulo one. This uses Baire category, testing
the extra level $g(0)$ to exclude a center hit. The
[forward torus theorem](smoothing-tuple-torus.md) then gives all
right angles independently.

## When every such rotation is resonant

At $A=0$ opposite denominators satisfy $1/D_i+1/D_j=1$.
The corresponding right turns sum to $s/n$. For $s=1$ this gives
an integer relation for **every** common left angle
(`antipodal_sum` and `locked_angles`). Subtracting the complementary
term and applying the exclusive zero argument shows that every local
constant relation gives equal coefficients to these two points
(`antipodal_coeff`).

The useful consequence is freedom to rotate that pair in opposite
directions about one, leaving the other points fixed. In general
[`displace_of_local`](../../TDCSG/Smoothing/SigmoidPolesMotion.lean)
takes a continuous family of finite tuples parametrized by a Baire
space, where countable intersections of dense open sets are dense.
The family lies in a closed set preserved by a twist with continuous
profile. A direction orthogonal to every integer relation holding
on a neighbourhood is available throughout the family. The Baire
property and the torus criterion give the motion on a dense subset.
Closedness supplies it even at points with additional relations.

1. Rotate the chosen antipodes to $ir,-ir$. Opposite right rotations
   produce conjugates $w,\bar w$ with $w$ on a circle about one of
   radius $\sqrt{1+r^2}>1$.
2. The common left turn $f(|w|)$ varies on every arc. Each level meets
   the circle in at most two points by injectivity. Thus a common left
   rotation of just this pair is available. Nearby choices of $w$
   remain nonreal and can have $|w|\ne r$.
3. For those choices the pair now has nonzero offset $A$. Apply
   `right_single` to its left angular family. This frees one right
   rotation alone. By closedness the same motion is available back at
   $ir,-ir$.
4. A single moving point on its right circle also has a varying left
   turn. The same argument frees its individual left rotation. Undo
   the common alignment in the closure. For an unpaired point
   `right_single` already supplies the individual right rotation.

See [`independent_left`](../../TDCSG/Smoothing/SigmoidPolesPair.lean).
Induction and closedness now give the whole product of left circles.
At each step approximate a chosen target by points missing the finitely
many other coordinates. This maintains distinctness through the induction
and permits collisions in the limit. Apply
[product propagation](../../TDCSG/Smoothing/TuplePropagation.lean).

## Reproduction and limits

```sh
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake build TDCSG.Smoothing
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake env lean scripts/smoothing/SigmoidPoles.lean
```

The [checks](../../scripts/smoothing/SigmoidPoles.lean) use order two and multiplier
one on both sides. The left threshold is zero and the width is
$1/\log\sqrt2$, giving $f(1)=(\sqrt2-1)/2$. The right threshold is
$\sqrt2$ with width one. Both profiles satisfy `SmallTurns`.
`resonant_dense` checks the conjugate pair $i,-i$ with equal turns
at both centers and persistent right resonance after every common left
rotation. `cross_targets` checks simultaneous approximation from
$1,-1,i,-i$. Using the left profile on the right instead,
`cross_unlocked` checks the dense set of angles for the same four seeds.
Axiom checks report `propext`, `Classical.choice` and `Quot.sound`.

The result gives no word-length bound. Starting points on different left
circles and access to irrational turns from arbitrary initial configurations
remain separate questions. See the [finite configuration argument](smoothing-tuples.md).
