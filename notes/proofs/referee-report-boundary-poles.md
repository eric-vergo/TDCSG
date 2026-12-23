# Referee report on fivefold radius recovery and common logistic words

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [physical width](walls-orbit-meter.md) and [common circle](smoothing-sigmoid-poles.md)
claims in the [synthesis](inverse-synthesis.md) agree with the Lean statements.
I checked the definitions, imports and proofs and ran independent tests through
`import TDCSG` before comparing the written arguments.

## What survives missing orbit points?

For closed disks at $-1,1$ with orders five, take any infinite orbits
at $r<s$, with independently chosen seeds. The threshold is 1-Lipschitz.
[Thickening](../../TDCSG/Walls/OrbitMeterBase.lean) therefore places each closed
ball of radius $s-r$ centred in the first orbit’s closure inside the
second orbit’s accumulation set.
Only the upper radius needs to exceed the first infinite radius $F$.
At $F$ the strict sublevel is empty, yet every infinite orbit has an
accumulation point by compactness.

The [inverse](../../TDCSG/Walls/OrbitMeter.lean) recovers the radius from
diameter or one fixed unit width. The sharp inverse constant is $1/2$.
`recover_after_finite_deletions` checks both formulas after any finite
deletion. Above $F$ the remaining closure still contains the entire
accumulation set. At $F$ the minimum admissible radius already gives
the lower bound. Changing projection can destroy uniqueness. From the
necklace radius onward, the horizontal width at $r$ equals the vertical
width at $r+1$, even for seed zero.

A nonempty subset covering its orbit to distance $\varepsilon$ yields a
radius estimate in $[r-\varepsilon,r]$ from its diameter. Lean's real Hausdorff
distance to the empty set is zero, so the nonemptiness matters.
The [sampling checks](../../scripts/walls/OrbitMeter.lean) allow arbitrarily
large shared finite subsets. A bound on the word depth needed for
coverage remains separate.

## Which angular relations obstruct motion?

For the twists at $0,1$, the left profile is continuous on $\mathbb R$,
injective on positive radii and irrational at the common starting radius
$r>0$. The right profile uses squared distance, positive order $n$ and
nonzero multiplier $s$ and width $h$ of either sign.

For one antipodal pair at $R^2=r^2+1$, `centered_pair_sweep_iff` finds a
dense set of common left angles avoiding the right centre and all nonzero
integer relations modulo one exactly when $s/n$ is irrational. The
[local coefficient test](../../TDCSG/Smoothing/SigmoidPolesRight.lean)
forces equal coefficients on the pair. With two pairs, subtracting
their equal sums gives a fixed relation for every angle and multiplier.

Even then, opposite right rotations and a varying common left radius
[free one coordinate](../../TDCSG/Smoothing/SigmoidPolesPair.lean) in the
closure. For finite tuples, simultaneous density holds exactly when
the starts are distinct under the stated hypotheses. For each ordered target tuple
and each positive tolerance, one forward word works for all coordinates.
Two distinct starts can approach the same target arbitrarily closely
and never collide exactly.
Dropping irrationality can trap the seed $1$ when $f(r)=r$. No length
bound follows.

## Verification

I rechecked the nine source files individually and ran both original
scripts and the [nine review theorems](../../scripts/reviews/BoundaryPolesReview.lean).
Axiom checks for all 97 public theorems in those modules and all nine
review theorems reported only `propext`, `Classical.choice` and `Quot.sound`.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.Walls.OrbitMeter TDCSG.Smoothing.SigmoidPoles TDCSG
for file in TDCSG/Walls/OrbitMeter*.lean TDCSG/Smoothing/SigmoidPoles*.lean \
    scripts/walls/OrbitMeter.lean scripts/smoothing/SigmoidPoles.lean scripts/reviews/BoundaryPolesReview.lean
do
    caffeinate -i lake env lean "$file"
done
{
    echo 'import TDCSG'
    echo 'open TDCSG.Walls.OrbitMeter TDCSG.Smoothing TDCSG.Smoothing.SigmoidPoles'
    awk '/^theorem / {print "#print axioms", $2}
         /^@\[simp\] theorem / {print "#print axioms", $3}' \
        TDCSG/Walls/OrbitMeter*.lean TDCSG/Smoothing/SigmoidPoles*.lean
} | caffeinate -i lake env lean --stdin
~~~
