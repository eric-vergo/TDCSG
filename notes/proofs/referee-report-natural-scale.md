# Independent review of natural boundaries and unknown exit widths

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The [dyadic boundary](holonomy-natural-boundary.md) and
[harmonic single-cut inverse](holonomy-scale-recovery.md) pass
review. The separately written [general width design](holonomy-width-design.md)
also passes, including the strict determinant for distinct positive
frequencies, the target-wise adaptive lower bound, the sharp local
noise exponents, the complete interval of feasible widths and the
terminating exact reciprocity test. The interval result starts from a
feasible transcript. With closed-interval comparators, both endpoint
cuts contribute one at every frequency. The Mellin and reciprocity
arguments use interior cut laws.

## Dyadic natural line

I checked the analytic, meromorphic and path claims in the five
NaturalBoundary modules. With frequencies $y_n=2^{n+1}$ the
$(2j+2)$nd exponential term gives the summable upper bound
$(2j+2)!/y_n$ for each derivative term on the closed half-plane.
The sum from $n=k$ is $(2j+2)!/2^k$. On the open half-plane the
formal derivative gives the actual derivative. On the boundary it
gives the continuous limiting jet. At a dyadic phase the Taylor
derivatives of the remaining tail have one sign, so any fixed
Taylor sum at positive displacement dominates $e^{h y_n-\sqrt{y_n}}$
for every retained $n$. The proof uses one term at a time. The next
higher dyadic phase is distinct from the marked point and lies in
every sufficiently small punctured neighbourhood, as needed for
the meromorphic obstruction. A nonzero meromorphic multiplier
may vanish at the marked point because its punctured germ is
invertible.

The relative sheet of the initial function is clopen in the
holomorphic element space. At a boundary limit the identity
theorem applies on the convex intersection of a local analytic
disk and the left half-plane. This would give an extension
forbidden by the pointwise obstruction. The resulting lift criterion
tests every point of the path, including an isolated touch.
Its disk-word transport form requires a universal word chart.
The positive mass proof uses $a\ge0$, while the series and
path theorem allow any real $a$.

For the written Mellin transfer, letting $d=\min(t,1-t)$ and
clearing the two coshes gives
$$
 K_d(u)-e^{-2Ldu}=
 \frac{e^{-2L(1-d)u}-e^{-2L(1+d)u}}{1+e^{-2Lu}}.
$$
The derivative bound $8Le^{-Lu}$ follows from numerator rates
in $[L,3L]$ with sum $4L$, the bound $2Le^{-2Lu}$ on the
denominator derivative and the denominator lower bound one.
It is uniform near both physical cut endpoints after folding.
For a fixed cut, integration of $u^s(-K'_d(u))$ gives
$\Gamma(1+s/2)\pi^{-s/2}\mathbb E_d X^{-s/2}$ by substitution
at fixed $X>0$ and absolute convergence. The leading
exponential gives the stated gamma factor times $d^{-s}$.
The error integral and every derivative in $s$ converge
uniformly on compact subsets of $\Re s>-1$. Integer positive
moments follow uniformly from the Taylor expansion in $u^2$
at zero by monotone convergence. Less-than-integer moments
then follow by domination. This proves holomorphy on the whole
initial half-plane, using the negative moments from the strip
when $a>0$. For Lean's boundary transfer the only overlap
identity needed is on $-1<\Re s<a$. Both gamma arguments have positive real parts throughout
the overlap strip and at the boundary, giving the regular
nonzero factor.

The written Gevrey lower bound selects $j=2^k$ and $y_n=4j^2$.
The two outward geometric ratios are bounded by
$[2e^{-2(\sqrt2-1)}]^j$ and $[e^{2-\sqrt2}/2]^j$. Both bases
are below one. The sum of both tails falls below half the central
term, independently of phase. Together with the factorial upper
estimate this gives exact order two and zero Taylor radius at
each point. The finite positive replacement keeps an arbitrary
finite initial segment. A fixed basis for the remaining observation
vectors spans their integrable tail sum. Its signed correction
coefficients tend to zero, which preserves positivity in the
retained basis masses and restores normalization via the constant
coordinate. This applies to any finite transcript of bounded raw
tests or of the integrable boundary jets, and gives total
variation convergence. The endpoint integral, Gevrey lower bound
and positive replacement are written arguments.

## Single-cut recovery

The two cleared harmonic readings give the centered second
moment $V=k(C^2-c^2)$ with $k>0$ for an interior target.
At the midpoint, $X\ge1$ and $aC=1$ force $c=C$. Off
the midpoint the third cleared reading gives the weighted
moment $qV$. The pointwise bound $X\ge1$ gives $qV\ge V$,
and the displayed polynomial factorization gives $q<1$.
The resulting vanishing integral forces support on the
two reflected cuts almost surely, and the midpoint law is
an actual Dirac measure. The assumption is measure one on
the closed cut interval. I checked the inverse domains
$C>1$, $a^2-b>0$ and $aC\ge1$, so the real arcosh expressions
recover positive width and the relative folded coordinate.

I independently evaluated the rational four-bin profiles and the
two-reading collision with exact fractions, and checked both
error identities over 4,680 exact pairs of target and competitor
laws in the cosh coordinate. For the error bounds, $R_2\ge0$
first confines $c$ by $\sqrt2 C$ at $\epsilon\le k/6$.
The margin for $q$ then gives the stated $M$ and $N$ using
$c+C\ge2$. The secant bound follows from the hyperbolic
difference formula and $\sinh z\ge z$ for $z\ge0$.
At a midpoint the first moment and $\cosh z-1\ge z^2/2$
supply the separate squared-distance bound. The exact
moment identities and secant transfers have Lean proofs.
The assembled constants and sharp perturbation examples
are written.

The independent arbitrary-triple proof also works. Strict Jensen
monotonicity at the first two frequencies excludes every larger
width. For a smaller width the two cleared cosh measures
have the given two-atom comparator. When both comparator
nodes are positive, the interpolant $P=x-\sum c_i\cosh(u_i x)$
has exactly two double zeros. Its derivative has a further
zero between them, using up the zero allowance from the
bound on $P''$. Thus the sign given by $P'(0)=1$ and the
double roots persists everywhere off those nodes. If one
comparator node is zero, the even cosh bound counts that
zero with half its order in the folded variable. The mass and
first cosh reading then force a unit atom at zero, contradicting
the smaller-width comparator's strictly positive lower bound.
The arbitrary-triple proof is written, and also follows from
the general width theorem.

## General designs and exact decision

I verified the independent equal-grid proof using the maximum
principle for the angular derivative. For arbitrary frequencies
the confluent kernel minors are strictly positive because the
consecutive-power term in Cauchy–Binet is strictly positive
even for evaluation at zero. The resolvent maximum principle
gives strict alternating derivatives for the prepended row
$q$. The successive operators $k_j-v\partial_v$ kill the
chosen powers without killing $q$, and Rolle controls the loss
of zeros. Deformation to $v^{-1}$ fixes the determinant
orientation. Expansion on the prepended row yields
$\operatorname{sign}H'=\operatorname{sign}((-1)^{n-1}c_n)$.
The smaller-width separator must put a double zero **in
$x^2$** at a midpoint. For an endpoint cut, adding a single
root and reversing the leading coefficient preserves the
required sign of $H'$.

For the adaptive lower bound I checked the width derivative at
fixed positive folded positions. The moment condition
$g'(b)=0$ reduces it to a nonzero signed average of $H'(W-b)$.
This excludes every nonzero annihilator of the Jacobian. An
endpoint moves with width in the feasible-interval argument.
The contribution of such an endpoint cancels because $H'(0)=0$,
and the first reading below one ensures another contribution
of strict sign. Perturbing by a positive dyadic law retains the
natural line and yields the full target transcript. The
infinite-width limit uses the distance $W-x$, including a
point at infinity. At finite widths the smaller-target separator
remains uniformly useful in this limit. Near a finite target
the crucial signed corrections are first order in the width
error. After fixing width, the support certificate controls
squared displacement, and the fixed evaluation matrix controls
the rounded masses.

I checked the closed-endpoint classification directly in the
two-frequency design $p=1,2p=2$. If $c=\cosh W$, the mean
$m_1=a_1c$ and second moment $m_2=a_2c^2+(1-a_2)/2$ are
feasible exactly when $1\le m_1\le c$ and
$m_1^2\le m_2\le(1+c)m_1-c$. The lower and upper bounds are
realized by a Dirac mass and an endpoint mixture,
respectively, so every intervening second moment is attainable.
For $(a_1,a_2)=(3/4,1/2)$ the allowed $c$ fill
$[(1+\sqrt5)/2,2]$. The lower end has both endpoints and
the upper has one positive interior atom. For $(1/2,1/7)$
one gets just $c=2$, with the midpoint. For $(1/2,1/3)$ the
interval is $[(3+\sqrt{17})/2,\infty)$, and a uniform law
for $e^{-(W-x)}$ gives the limiting moment pair. These
examples check the endpoint parity, singleton and infinite
end cases.

The reciprocity decision uses the shrinking dyadic query design
to obtain a width bound from the variance at two successive
frequencies. The first nonconstant Taylor coefficient is strictly
negative for an interior input, so the bound is eventually
available. The grid restriction bounds the reflected support
size. Thus the finite support search eventually settles every
input in the stated exact-real model. The literature comparison
in the design guide distinguishes the fixed-width Chebyshev
index and the inverse first-passage problem with an assigned
boundary and full exit distribution from the varying-width
finite measurement problem.

## Build, downstream clients and kernel

Lean 4.36.0 built the aggregate and three exit and return example
modules successfully in 10,692 jobs. It reproduced the existing
unused-tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`. The repository test driver passed
4,654 self-tests and checked sixteen animations with no engine
errors or label gaps below three pixels. These tests cover the
orbit engine and animations. Both supplied scripts passed as
Lean clients. I also ran fresh copies using only the public
`TDCSG.Continuation` and `TDCSG` imports, respectively. Eight
extra examples under `import TDCSG` checked positive normalized
masses at nonzero abscissae, an interior dyadic cut, obstruction
at a nonreal point, a lift on a constant path, the width
distance bound at a zero comparison width, the endpoint raw
reading and reflection of a quarter cut. A client opening both
namespaces can spell `NaturalBoundary.cut` to distinguish it
from `ReciprocalGrid.cut`.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG TDCSG.Continuation.ExitWalkExamples \
  TDCSG.Continuation.ReturnResolventExamples TDCSG.Physics.DyadicReturnExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/NaturalBoundary.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ScaleRecovery.lean
```

| Defining module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| NaturalBoundary | 15 | 6 | 0 | 0 | 0 |
| NaturalBoundaryLine | 3 | 0 | 0 | 0 | 0 |
| NaturalBoundaryPath | 11 | 2 | 1 | 1 | 1 |
| NaturalBoundarySeries | 15 | 4 | 0 | 0 | 0 |
| NaturalBoundaryTaylor | 3 | 0 | 0 | 0 | 0 |
| ScaleRecovery | 13 | 5 | 0 | 0 | 0 |
| ScaleRecoveryBasic | 9 | 2 | 0 | 0 | 0 |
| ScaleRecoveryStability | 2 | 0 | 0 | 0 | 0 |

All 93 public roots from these eight modules passed `#check` and
`#print axioms`, including generated public declarations. The source
scan found no placeholders, `native_decide` or new axiom
declarations. Both the printed and exported dependencies contained
exactly `propext`, `Classical.choice` and `Quot.sound`. The default
kernel accepted the 332,437,840-byte export from an empty environment.
I checked each root by name and kind among 38,068 theorems,
9,791 definitions, 953 inductives, 1,044 constructors and 955
recursors. The export covered the transitive dependencies of the
93 selected roots under the public aggregate import.

Use the [kernel replay recipe](referee-report-physics-kernel.md#reproducing-the-replay)
and [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
with this defining-module selector and the counts above.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.NaturalBoundary, `TDCSG.Continuation.NaturalBoundaryLine,
    `TDCSG.Continuation.NaturalBoundaryPath, `TDCSG.Continuation.NaturalBoundarySeries,
    `TDCSG.Continuation.NaturalBoundaryTaylor, `TDCSG.Continuation.ScaleRecovery,
    `TDCSG.Continuation.ScaleRecoveryBasic, `TDCSG.Continuation.ScaleRecoveryStability].contains m
```

The Chebyshev index provides a route from fixed-width moment
geometry into the variable-width problem. It leaves the strict
derivative sign to the kernel. A useful next discriminating test
is to repeat the determinant argument for coalescing frequency
nodes representing frequency jets. One would need to preserve
a strict sign after dividing by the coalescing Vandermonde, as
well as maintain the endpoint derivative under width variation.
