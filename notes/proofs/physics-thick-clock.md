# How much angular error can a marked disk clock tolerate?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Keep the $p$ ticks at $-1+u\exp(2\pi i k/p)$, with $|u|=1$. Enlarge
both closed disks to a common radius $1\le R<3$. The left order is
$p$, the right order two. A positive left power **subtracts** ticks.
A signed block counts once regardless of exponent. All statements
concern the plane projection of the actual disk word.

## A fixed word with angular clearance

Write $u=\exp(ix)$, $|x|\le\pi$, $\delta=2\pi/p$ and
$\alpha=\arccos((5-R^2)/4)$. The squared right distance at tick $k$
is $5-4\cos(x+k\delta)$. For $p>1$ the right disk sees exactly tick
zero if and only if

$$
|x|\le\alpha,\qquad |x|+\alpha<\delta.
$$

Touching the intended tick suffices. Touching the nearest other tick
breaks isolation. Throughout this window the original five-block
`SensorBlocks.pair` works unchanged for every prescribed pair of
distinct inputs and distinct outputs. For a two-fibre detector and a
prescribed unit multiplier, one word works for all
$|x|<\min(\alpha,\delta-\alpha)$ when $0<\alpha<\delta$.
At $R=1$ the window collapses to zero. The calculation covers
isolation. An individual word could also work over a wider interval.
See [singleton_iff, uniform_pair and uniform_acquire](../../TDCSG/Physics/ThickClockPhase.lean).

## When several ticks pass

Let $S$ consist of ticks passing the closed right test. For any level,
including composite levels, **a nonempty proper $S$ suffices for all
ordered pairs of distinct ticks**. An empty or full $S$ allows only
a common translation on return to the register.

Indeed, a nonzero translation cannot preserve $S$. On each of its
orbits the mean of the unit vectors is zero by the geometric sum.
An active orbit and an inactive orbit would have strictly ordered
mean real parts. Thus for $a,b\mapsto c,d$ choose $i,j\in S$ with
$i+b-a,j+c-d\notin S$. Chronologically,

1. Translate $a$ to $i$ and park it by the right half-turn.
2. Translate the other tick to $j$ and turn right again. This releases
   the first tick and parks the second.
3. Translate the first tick to $j+c-d$, release the second and
   translate $j$ to $d$.

Each parked point has left distance at least three. This gives seven
blocks and applies to any two-fibre detector via its actual marks.
The choices can depend on registration. See
[escape, exchange_spec, acquire, rigid and moves_iff](../../TDCSG/Physics/ThickClock.lean).

## Exactly five or seven

Suppose all four endpoints are outside $S$, the directed difference
changes, and $S$ is nonempty. Put $e=b-a$ and $f=d-c$. Five blocks
are optimal if some $i\in S$ has both $i+e,i+f$ outside, or both
$i-e,i-f$ outside. Otherwise seven are optimal.

Split a word of length at most six at the middle and run the output
side backwards. From exterior ticks, each half of at most three
blocks can leave a tick on the main register after a common shift,
or parked after another common shift. Two ticks on the same register
at the meeting point would preserve their difference. Hence one must
be parked. Its index must agree from both ends, forcing exactly the
common parking condition above. With halves of at most two blocks the
parking shift and main shift coincide, precluding any change of
difference. See [short, five_le and five_iff](../../TDCSG/Physics/ThickClockSharp.lean).

Two distinct active ticks exclude isolated active ticks by the cosine
test. Reversing adjacent exterior ticks for $p>2$ therefore costs seven
whenever at least two ticks are active. At $p=4$, $R=2$, $x=-\pi/4$,
the active ticks are 0 and 1. The swap of 2 and 3 realizes this bound.
See [no_isolated and sharp](../../TDCSG/Physics/ThickClockPhase.lean)
and the [downstream checks](../../scripts/physics/ThickClock.lean).

The acquisition fixes marked endpoints. It leaves the detector
phases and their calibration to the observer. At radius two on
the square, a [single word across opposite registrations](physics-shared-clock.md)
can require ten signed powers. The shift obstruction holds at every
order. Sufficiency beyond this square remains open.

## Replay

```sh
lake build TDCSG.Physics.ThickClockPhase
lake env lean scripts/physics/ThickClock.lean
```
