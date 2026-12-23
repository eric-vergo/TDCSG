# Independent review of Mahler values and the principal collision threshold

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The height estimate, tail criterion, algebraic-value theorem and threshold application pass independent Lean checks. I compiled all eight Mahler modules from source in an isolated build directory, ran the existing and new controls, and inspected the axiom reports before comparing the prose. The reports listed only `propext`, `Classical.choice` and `Quot.sound`.

## Scope and proof checks

- `log_bound` fixes an orbit constant before the degree bound and polynomial are chosen. Its additive constant is chosen after both, and the inequality holds at every nonzero sample. `power_bound` absorbs that additive cost after a cutoff for the chosen test. The small rational constant control rules out a shared cutoff across polynomials. This estimate uses algebraicity of both coordinates, permits arbitrary rational `r` and has no restriction on the real starting point. `auxiliary_sharp` tests the uniform bound using the substitution $Y=X^{d+1}$. [Height and cancellation](holonomy-mahler-height.md)
- `exists_zeroTail_iff` applies for $b\ge2$, $0<x<1$ and arbitrary real $y$. Minimal positive $Y$-degree gives the rational difference, and coprimality after substitution forces its reduced denominator to be constant. The graph translation then forces the algebraicity of $y-q(x)$ and gives `zeroTail.all` for the same polynomial. These proofs work for any constant coefficient of `r`. [Tail criterion](holonomy-mahler-tail.md)
- `isAlgebraic_weighted_iff` assumes $r(0)=0$ and algebraic $0<x<1$. In `exists_zeroTail_of_weighted` the choice of $d$ with $x^dH<1$ precedes the choice of the auxiliary polynomial, so its coefficient cost can be absorbed without a bound uniform in those coefficients. `all_of_infinite_hits` retains $r(0)=0$ and permits arbitrary real $y$ and $0<x<1$. Its analytic proof uses the nonzero orbit points converging to zero, and `zeroTail.all` then recovers the early samples. [Value and sparse-return theorems](holonomy-mahler-value.md)
- `transcendental_threshold` supplies the earlier conditional reduction with `transcendental_dyadic`, and `sInf_collisions` identifies the number with the actual unattained infimum. At that weight, `threshold_reading_iff` uses `ExceptionalReading.algebraic_irrational` for positive levels. The equality is for the real ordinary series, with whole rows compared up to global conjugation. Levels 5 and 25 witness ambiguity of the presentation modulus, and positive prime levels against level one witness the absence of a uniform positive gap. The threshold is a series weight. [Holonomy overview](../holonomy.md) [Endpoint controls](../../scripts/continuation/MahlerValue.lean)

The cited Theorem 0.1 is Kurt Mahler's dyadic result as presented by Boris Adamczewski. Its domain includes complex algebraic arguments with $0<|x|<1$. The checked Lean value criterion uses positive real arguments. The citation supplies historical context and the threshold proof closes in Lean. [Boris Adamczewski, *Mahler’s Method*](https://adamczewski.perso.math.cnrs.fr/Mahler_Selecta.pdf#page=1)

## Independent controls

- `MahlerReview.mixed_not_coboundary` and `mixed_value` use the base-three summand $X+X^2-2X^3$. Its degree is divisible by three and it vanishes at one. Comparing the coefficient of $X^2$ still rules out a polynomial difference and yields transcendental values at the allowed algebraic arguments.
- `MahlerReview.threshold_hits` proves the exact hit set $\{0\}$ for $(1-X^2)Y-X$ on the dyadic remainder orbit started at the true collision threshold. The crossing gives the first hit and strict decrease of the first coordinate rules out every later hit.
- `MahlerReview.finite_hits_transcendental_shift` takes the coboundary $X-X^3$ and initial remainder $x+\text{threshold}$. Every nonzero polynomial has finitely many hits because an infinite hit set would make the threshold offset algebraic.

[Independent Lean controls](../../scripts/reviews/MahlerReview.lean)

The chain-sum test for deciding the polynomial difference condition and the sparse-return case $r(0)\ne0$ remain outside the checked Lean statements. For the chain-sum test, comparing successive coefficients on each chain $m,mb,mb^2,\ldots$ with $b\nmid m$ gives a finite telescoping sum. For character recovery, exact separation at this transcendental endpoint still leaves a quantitative question for any fixed finite set of levels.

## Reproduction

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.Continuation.MahlerAuxiliary TDCSG.Continuation.MahlerHeight \
  TDCSG.Continuation.MahlerTail TDCSG.Continuation.MahlerValue \
  TDCSG.Continuation.MahlerValueSparse TDCSG
for f in scripts/*/Mahler{Auxiliary,Height,Tail,Value,Review}.lean scripts/continuation/PrincipalFloor.lean; do
  caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$f" || exit 1
done
~~~

The isolated source build used `lean -o` on `MahlerBasic`, `MahlerAuxiliary`, `MahlerHeightPolynomial`, `MahlerHeight`, `MahlerTail`, `MahlerValueSeries`, `MahlerValue` and `MahlerValueSparse`, in that order. Its `LEAN_PATH` used the freshly compiled Mahler modules and the existing dependencies. The main session handles kernel replay.
