# Independent review of signed caps and switch substitutions

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The signed exponential contour splits its forward support before it
loses its outer axis crossing as the scaled gap decreases. At seven, the
five-copy switch rule gives an algebraic orbit budget. Its boundary
directions exclude it throughout the certified bracket for the first
radius. Its nested endpoints also fail every uniformly bounded finite
tube cover in the six coefficient coordinates.
[Signed cap proof](smoothing-signed-cap.md) ·
[Switch substitution proof](critical-switch-substitution.md)

## Signed support and sampling

The two rates in the exact inversion are positive. The strict support
theorem uses $0<\alpha<\beta$, positive squared radius at $h=\alpha/\beta$
and a nonnegative abscissa there. If this ratio is feasible it maximizes
the abscissa over all ratios. If it exceeds the axis boundary, the
earlier feasible axis point wins. Points at smaller ratios lose by the
logarithmic tangent bound, and all later ratios have smaller squared
radius than the axis point. The ordinate equation then gives exactly two
reflected maximizers above the gap threshold and a single point at
equality and below it. The slope of the axis gap at the support ratio is
positive. This excludes identifying that support transition with the
radial fold. The separate concrete Lean example at $R=4$, $d=0$,
$\alpha=1$, $\beta=2$ has positive supporting ordinate.
[Inversion and support](../../TDCSG/Smoothing/SignedCap.lean) ·
[Threshold](../../TDCSG/Smoothing/SignedCapThreshold.lean) ·
[Concrete check](../../TDCSG/Smoothing/SignedCapCheck.lean)

The Gaussian signal uses the inverse of the actual slow potential as
its baseline. The radius shift is of order $E/R$, with angular
Lipschitz constant of order $E/\sqrt R$. Quadratic cosine loss
therefore bounds the advantage of changing rays by order $E^2/R^2$.
Translation is exactly a first angular harmonic in support. From
angular means the Lean readout controls the center in the sum of
absolute coordinate errors, and its residual bound applies to any
weighted frame with the recorded first and second moments.
[Comparison inequalities](../../TDCSG/Smoothing/SignedCapBounds.lean) ·
[Frame estimate](../../TDCSG/Smoothing/SignedCapReadout.lean)

The matching-sign Gumbel estimate localizes the physical squared
radius by radial monotonicity. For either sign on a localized collar,
the weighted mean vector field annihilates the level to first order.
The angular drift has positive order $e^{-\alpha b_n}$ and the accumulated
second-order level drift is smaller than $n^{-1/8}$. With
$N=n^{1/2+o(1)}$, the maximal bounded-increment bound at that tolerance
beats the union bound over $n+1$ deterministic starts. The maximizing
index can be chosen from the whole prefix. If its following block
would exceed the deadline, the preceding block suffices. If that block
started below the collar, the estimate from its first entrance would
prevent the necessary rise to the maximizing level. The positive-log
chart for the opposing potentials can instead assign the target level
to a point in a fixed compact at step zero. The signed trough therefore
retains the physical localization hypothesis. The near-cancellation
sampling theorem with $D>1$ starts on the regular outer graph.
[Stochastic arguments and their hypotheses](smoothing-signed-cap.md#completing-a-turn-without-selecting-a-stopping-time-at-the-peak)

The stationary point of the scaled radial gap approaches $c=1$,
while the support ratio is $k=R(1-\alpha/\beta)\to2$. The corresponding
gap limits are $1$ and $2-\log2$. In the tilted limit the abscissa
loss bound localizes maximizing ratios throughout the angular gap.
At exact finite tuning the expansion at $k$ has quartic ordinate
loss, and optimizing the quartic gives the $4/3$ support exponent.
The radial and tilted limits, sampling and the quartic normal form
use written arguments. I reproduced the deterministic contour replay
and independently solved the collinear tangency equations with
65-digit decimal arithmetic. At $R=2048$ the two gaps were
$1.002986194387$ and $1.309501154387$, with deviations from their
first-correction formulas of about $-4.342227\cdot10^{-6}$ and
$-3.750896\cdot10^{-6}$. A separate Cartesian solve gave absolute
ordinates $0.678196167322$, $0.435529885595$ and $0$ at scaled gaps
$0.85,1.12,1.5$. The first case misses the outer forward axis and
the second retains it. The numerical comparison has no certified
rounding bound. [Deterministic replay](../../scripts/smoothing/SignedCap.lean)

## Switch arithmetic, boundary directions and tubes

The prime-power result is an exact congruence for endpoints of finite
unrestricted blocks. Every block lifts to an integral polynomial with
coefficient sum equal to its signed label change. The kernel of
evaluation at the primitive root consists of multiples of the monic
cyclotomic polynomial. Its value at one is the prime. Conversely one
can correct the coefficient sum by a multiple of that polynomial,
realize the balanced part by pairs in either orientation, and append
the remaining zero-index step. At the prime two the two signs agree
in the residue field, so the congruence permits either orientation
for a nonzero residue on an odd block. At seven the contraction has
residue five, of order six, so the third power reverses the endpoints.
The paired rule can use the first power because its source and target
are even blocks. [Endpoint theorem](../../TDCSG/CriticalRadius/SwitchSubstitution.lean) ·
[Sevenfold powers](../../TDCSG/CriticalRadius/SwitchSubstitutionSeven.lean)

The five-copy chronology is $0,5,2,5,2$. The folded replay includes
every intermediate visit and the starts of the copies. The proper
prefix norms are approximately $0,1,1.246980,0.554958,1.030048$, and
the resulting physical budget is about $4.4314304432$. The infinitely
many endpoints have norms decreasing strictly because the base
displacement and multiplier are nonzero and the multiplier has
modulus less than one. The symmetrized folded orbit is a finite union
of images of the physical orbit, so the actual left-center orbit is
infinite at this radius. [Folded replay](../../TDCSG/CriticalRadius/SwitchSubstitutionCopies.lean)

A switch touching one fixed disk label near a common point has the
same opposite-end template whether it enters or leaves that label.
The translated direction set shifted by three is disjoint from the
original set, giving a joint bound of three. The 45-switch theorem
requires injectivity in (pulled-back center, disk label). Its
infinite-range corollary allows revisits. For a fixed substitution word
of even blocks containing genuine switches and sharing one endpoint
label, all sufficiently high block boundaries lie uniformly near the
initial offset. First- and last-letter cycles consequently use at most
three boundary directions between them. All seven letters occur by
level three in the five-copy rule and its first-letter map fixes each
one. This excludes the rule at $r\le1.6236$, including any recentering.
The primitive two-letter example $A\mapsto ABA$, $B\mapsto AAA$ checks
that primitivity leaves room for letters confined to interiors.
[Local restriction](../../TDCSG/CriticalRadius/SwitchSubstitutionBoundary.lean) ·
[45-switch theorem](../../TDCSG/CriticalRadius/SevenDirectionSearch.lean)

The two conjugate values of the contraction are approximately
$-2.60387547$ and $3.49395921$. Their sixth powers are about $311.689$
and $1819.311$. For a nonzero displacement, division by its images
and taking real parts gives one real linear map on the six
coefficient coordinates. A sup-normalized normal annihilating the
image of a chart direction turns same-color residual diameter into
a uniform projected diameter. This also works when the direction maps
to zero. On any window of $2M+1$ samples one color has a triple.
For a triple the determinant of the two differences is bounded
below by $(9/16-1/4)a^j b^k$ and above by $2Bb^k$ in a strip of
projected diameter $B$. The resulting restriction $a^j\le8B$ fails
on sufficiently late windows. The conclusion covers codings retaining
these endpoints. The search for other witnesses at the first radius
can still use the varying-tube criterion.
[Strip theorems](../../TDCSG/CriticalRadius/SwitchSubstitutionTubes.lean) ·
[Tube criterion](critical-planar-rank.md#varying-tubes-at-the-first-minimum)

For a scalar substitution, reversed occurrence paths approximate the
prefix closure by completing each finite address to the root and
using the root's zero-digit loop. A stationary maximizing policy
gives an eventually periodic address in each support direction.
With several positive decaying rates and polynomial factors, one
cutoff works across finitely many policies and edges for a fixed
support direction. Strict tail improvement at one vertex prevents
a policy cycle. Telescoping proves optimality for the final policy
after that cutoff. As a control, in a one-vertex graph with digits
$0$ or $(2^{-k},-4^{-k})$, direction $(\epsilon,1)$ can put the first
strict improvement arbitrarily late. A common cutoff over directions
would require a further argument. The compact unit-mode argument
uses the unique enclosing center along isometric edges to write
bounded modes as differences of vertex offsets.

A minimum disk contact is the unique support point at its tangent
normal. Antipodal contacts give a squared radius by a conjugate
product. Three noncollinear contacts give the center by a nonsingular
linear system over the conjugation-stable input field. Thus a
scalar witness in $\mathbb Q(\zeta_7)$ with real cubic multiplier
puts its squared minimum radius in that cubic. If it were legal at
$F_7$, minimality would make the minimum disk attain $F_7$, giving
degree at most six. The prefix optimization and degree argument are
written. The exact value and algebraicity of $F_7$ remain open.
[Address and field arguments](critical-switch-substitution.md#algebraicity-of-the-exact-witness-radius-written)

## Replay and dependencies

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g') \
  TDCSG.Smoothing.SignedCapCheck
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/smoothing/SignedCap.lean
caffeinate -i lake env lean scripts/critical-radius/SwitchSubstitution.lean
~~~

The library, 23 example modules and separate signed cap check built
in 11,250 jobs. There were 20 unused-tactic warnings in
`CriticalRadius/Eight` and `CriticalRadius/Twelve`. The 4,654 self-tests
and 16 animation checks passed, with all animation labels separated by
at least three pixels. Both scripts passed. Fresh clients checked every
public declaration and printed its axioms through the
[main umbrella](../../TDCSG.lean) and separately through the
[Smoothing umbrella](../../TDCSG/Smoothing.lean) and the three
SwitchSubstitution entry modules named in
[the replay script](../../scripts/critical-radius/SwitchSubstitution.lean). The
umbrella client also proved the one-point equality case at $R=4$,
the two allowed odd orientations at order four, and a three-sample
strip exclusion for $a=4,b=16,B=0$. The source hygiene check covered the
new Lean modules and scripts for proof placeholders, native decision
shortcuts and new axioms.

Use the [empty-environment replay](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := ["TDCSG.Smoothing.SignedCap",
    "TDCSG.CriticalRadius.SwitchSubstitution"].any (m.toString.startsWith ·)
~~~

| Family | Modules | Theorems | Definitions | Inductives, constructors and recursors | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| SignedCap | 4 | 22 | 8 | 0 | 30 |
| SwitchSubstitution | 5 | 29 | 13 | 8 | 50 |

The enumeration includes exported generated declarations. All 80 roots
matched their exported kinds. The default Lean 4.36.0 kernel accepted
the 266,104,633-byte format 3.1.0 export from an empty environment.
It contains 29,779 distinct theorems, 8,707 definitions, 830 inductive
types, 927 constructors, 832 recursors and two opaque declarations.
The export and client checks used only `propext`, `Classical.choice`
and `Quot.sound`. I checked the affected internal links and anchors,
parsed all eleven role files and compared the portable goal verbatim.

## Next tests

A clipped directional instrument can use the exact split test to
predict whether its scan includes either support point. Measuring
outer-component entry of the opposing random twists separately from
the inner zero-circle hits would test the missing link to a full
sampled turn from the core. For seven, enumerate substitutions with
at most three directions on the combined first- and last-letter
cycles, then check whether their legal interiors can supply the other
four directions at the certified radii. Preserve the nested
displacements during this test so the conjugate tube obstruction can
be checked on the same candidate.
