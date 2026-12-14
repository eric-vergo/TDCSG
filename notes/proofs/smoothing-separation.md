# Separating two seeds by the same forward word

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Put the twist centres at $0,1$. Assume each signed turn fraction is
continuous on $\mathbb R$, injective on the positive ray and strictly
between zero and a half turn in magnitude at positive radii. For any
$p\ne q$ and any real $B$ there is **one forward word** $W$ with

$$
|W(p)-W(q)|>B.
$$

The word may depend on both seeds and on $B$. Both centres are allowed
as seeds. In [Separation](../../TDCSG/Smoothing/Separation.lean),
`forwardWord` reads a list in chronological order, `false` for the
twist about $0$ and `true` for the twist about $1$. The empty list acts
as the identity. The theorem `forwardOrbit_eq_range` identifies the
images of one input under these words with its inductively defined
forward orbit. The pair statement is `exists_separating_forwardWord`.
[Independent review](referee-report-taylor-separation.md)

## One centre detects a radius difference

Suppose all common iterates of a twist about $c$ keep $z,w$ within $B$
of each other, and $|w-c|>B$. Iteration zero gives $B\ge0$ and $z\ne c$.
Write $u,v$ for the two unit multipliers. Each stays constant under its
own iteration because that twist preserves the radius. Put $a=u/v$.
Removing the unit factor $v^k$ gives

$$
|a^k(z-c)-(w-c)|\le B\qquad(k\ge0).
$$

If $a\ne1$, the sum of its first $N$ powers starting at exponent zero
has magnitude at most $2/|a-1|$. Summing the vectors and applying the
triangle inequality gives

$$
N(|w-c|-B)\le\frac{2|z-c|}{|a-1|}.
$$

Choose a natural number $N$ exceeding the right side divided by
$|w-c|-B$. The contradiction gives $u=v$. The two turn fractions
differ by an integer of magnitude less than one, so they agree.
Injectivity gives $|z-c|=|w-c|$. This is
`eq_radius_of_bounded_iterates`. This step needs no continuity.

## Moving a conjugate pair

Suppose all common forward words keep $p,q$ within $B$. By
[one-point density](smoothing-density.md), choose a prefix that takes
$q$ to $w$ within distance one of the real point $B+2$. Thus
$|w|>B+1$ and $|w-1|>B$. Let $z$ be the image of $p$ by that same
prefix. Injectivity keeps $z,w$ distinct, and all common suffixes
still obey the bound.

Apply the one-centre result at $0$ and at $1$. The two radii determine
a point up to [complex conjugation](../../TDCSG/Smoothing/Circle.lean),
so $z=\overline w$. Twist once about $0$. Both points have the same
multiplier $u$, and $|uw|=|w|>B+1$. The argument at $1$ applies again.
The new pair is still distinct, so $uz=\overline{uw}$. Cancelling
$z=\overline w\ne0$ gives $u=\overline u$, hence $u^2=1$. A turn of
magnitude strictly between zero and a half revolution excludes this.

## A finite list for bounded observation error

Fix a compact set $K$ of candidate seeds and a resolution $\delta>0$.
For each word $W$ the condition $|W(p)-W(q)|>B$ defines an open set
of pairs by continuity. These open sets cover the compact set

$$
\{(p,q)\in K^2:|p-q|\ge\delta\}.
$$

A finite subcover gives `exists_finite_separating_forwardWords`.
The list is fixed before choosing the pair, though different pairs
may use different words from the list.

For an error bound $E\ge0$ take $B=2E$. Run each experiment from the
same initial seed and record a position $y_W$ within $E$ of its endpoint.
Any two seeds in $K$ consistent with all the observations have images
at distance at most $2E$ in every experiment. They must be closer than
$\delta$ by `exists_finite_forwardWord_readout`. This bounds the diameter
of the compatible set for classical endpoint measurements. The proof
uses compactness and assumes exact twists between the preparation and
the bounded-error endpoint observation.

## Logistic and cubic turns

In [SeparationProfiles](../../TDCSG/Smoothing/SeparationProfiles.lean),
use $x=(1+\exp((\phi(r)-\phi(R))/h))^{-1}$ with $h>0$. The two profiles
are $(s/n)x$ and $(s/n)P(x)$, where $|s|=1$, $n\ge2$ and
$P(x)=3x^2-2x^3$. The radial coordinate $\phi$ is continuous and
injective at positive radii, with continuity required on all of $\mathbb R$.
The parameters and coordinates may differ across the two centres.

For $0\le x<y\le1$,

$$
P(y)-P(x)=(y-x)\bigl(3x(1-x)+3y(1-y)+(y-x)^2\bigr)>0.
$$

Together with $P(0)=0$ and $P(1)=1$, this proves strict increase and
the required bounds at every finite logistic input. See
`strictMonoOn_cubicActivation` and `dense_forwardOrbit_cubicLogisticTurns`.
The common-word results are `exists_separating_forwardWord_logisticTurns`
and `exists_separating_forwardWord_cubicLogisticTurns`.

## Replay

Build `TDCSG` and check the following example through its public import.
The two seeds are the centres and the
generators have opposite signs, different widths and different radial
coordinates.

```lean
import TDCSG
open TDCSG.Smoothing Set

noncomputable def act := forwardWord (logisticTurns id (-1) 2 1 1)
  (logisticTurns (· ^ 2) 1 3 2 (1/5))

example (B : ℝ) : ∃ l, B < dist (act l 0) (act l 1) := by
  have hi : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) := by
    intro a ha b hb he
    exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp he
  exact exists_separating_forwardWord_logisticTurns continuous_id (continuous_id.pow 2)
    Function.injective_id.injOn hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_ne_one B

#print axioms exists_separating_forwardWord
#print axioms exists_finite_forwardWord_readout
#print axioms exists_separating_forwardWord_cubicLogisticTurns
```
