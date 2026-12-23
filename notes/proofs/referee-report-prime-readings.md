# Referee report on exceptional prime readings

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The exceptional-weight theorems and both crossing brackets passed independent review. The plotted sign reversals give existence in two disjoint intervals. An independent integer coefficient certificate and Descartes’ rule give exactly two interior ties for levels 105 and 22, one in each interval. The Lean declarations `brackets` and `ties_exactly_two` check the brackets and the count on the public `ties` definition. The first tie lies between 0.88 and 0.89. [Library](../../TDCSG/Continuation/ExceptionalReading.lean), [coefficient certificate](../../scripts/reviews/PrimeReadingsReview.lean)

## Hypotheses and quantifiers

- The reading is the real part of the ordinary series starting at index one. For positive levels $N,M$ and $0<r<1$, the comparison polynomial uses the two separate periods, with a common initial factor $r$ removed. The two factors $1-r^N$ and $1-r^M$ are positive there. Real character digits are algebraic by the finite digit field. Rational row recovery at half weight proves the comparison polynomial is nonzero for inequivalent rows. Recovery at every rational interior weight rules out rational ties. The bound counts distinct roots and is strictly below $N+M$. Equality of rows is pointwise on natural indices, with one global conjugation allowed. [Polynomial comparison](../../TDCSG/Continuation/ExceptionalReadingBasic.lean), [rational recovery](../../TDCSG/Continuation/FullTrace.lean)
- The principal row at a positive level has digits $1$ on the coprime indices and $0$ elsewhere. The shared-prefix bound starts with the term at $R+1$ and has constant one. After normalizing by $1-r$, the limit from the left is $\varphi(n)/n$. The finite prime estimate preserves divisibility and coprimality tests in the chosen prefix while decreasing this density. Each induction step keeps finitely many strict comparisons by the tail bound and adds a strict comparison in the opposite order farther to the right. Continuity applied to each adjacent pair of samples gives disjoint open brackets. Thus for every $k$, each $0\le a<1$, positive starting levels and finite cutoff, one can choose a single pair and $k$ distinct algebraic irrational ties in $(a,1)$. The weights and enlarged levels are existential. [Sieve](../../TDCSG/Continuation/ExceptionalReadingSieve.lean), [principal estimates](../../TDCSG/Continuation/ExceptionalReadingPrincipal.lean), [induction](../../TDCSG/Continuation/ExceptionalReading.lean)
- A fresh public-import check specialized the induction to starting levels 2 and 3 with cutoff 5. For arbitrary $k$, one enlarged level is even and coprime to 3, the other is odd and divisible by 3, and the $k$ common weights form an injective family. A separate control shows the principal rows at 2 and 4 agree at every interior weight, since coprimality to 2 and 4 is the same. A rational interior weight always distinguishes the rows at 5 and 77. The different levels control and the rational control check the roles of the inequivalence and weight hypotheses. [Library entry point](../../TDCSG/Continuation.lean)
- The example at 5 and 77 ties in $(0.90,0.95)$. The author’s script also proves a level-24 collision between inequivalent characters, countability of the global exceptional set, infinitely many exceptions in each right-hand interval, and recovery by one transcendental weight. Its five-divisibility contrast is a statement about the level supplied to the reading. The transfer to golden disk contacts requires the separate contact theorem and a specified choice of level. [Principal example](../../TDCSG/Continuation/ExceptionalReadingExample.lean), [author’s checks](../../scripts/continuation/ExceptionalReading.lean), [holonomy exposition](../holonomy.md)

## Levels 105 and 22

Put $A_n(X)=\sum_{0\le i<n,\ \gcd(i+1,n)=1}X^i$ and
$P=A_{105}(1-X^{22})-A_{22}(1-X^{105})$. The signs of $P(r)$
and of the reading difference agree on $(0,1)$. The coefficients of
$P$ at degrees 126 and 125 vanish and the coefficient at degree 124 is
$-1$. Write $p_i=[X^i]P$ and put
$Q(t)=(1+t)^{124}P(1/(1+t))$.
Then
$$
[t^j]Q(t)=\sum_{i=0}^{124}p_i\binom{124-i}{j}.
$$
I checked the coefficients by exact integer expansion independently of
the inclusion–exclusion formula in the generator. In ascending order the
signs are zero at 0, positive at 1–3, negative at 4–14, positive at 15–123,
and zero at 124. There are two sign changes. Descartes’ rule bounds the
positive roots of $Q$, counted with multiplicity, by two. The substitution
is a bijection between positive $t$ and $0<r<1$, with nonzero derivative
and nonvanishing denominator. Exact signs $+,-,-,+$ at 0.88, 0.89, 0.97,
0.98 give two roots in disjoint intervals, so both are simple. The original
endpoint 0.90 also has a negative sign. Using exponent 126 instead multiplies
$Q$ by $(1+t)^2$, which preserves all positive roots with their
multiplicities. The Lean theorem counts distinct weights. The simple-root conclusion follows from the multiplicity argument above. [Independent Lean proof](../../scripts/reviews/PrimeReadingsReview.lean)

The checked SVG labels the first bracket $(0.88,0.90)$, the second
$(0.97,0.98)$ and each sign with the correct orientation
$P_{105}-P_{22}$. Its ten displayed terms agree with inclusion–exclusion.
The plotted line joins 136 exact rational samples rounded to the drawing
grid. The labels and caption make existence claims. The extra count comes
from the separate coefficient argument. The source, holonomy exposition,
research brief and role summary agree on the scope of the original sign
checks. Uniqueness in each bracket follows from the coefficient
certificate in this review.
[SVG](../figures/physics/exceptional-crossings.svg),
[generator](../../scripts/plates/SeparationPlate.lean),
[plate exposition](separation-plates.md),
[original proof note](holonomy-exceptional-reading.md)

## Replay and next test

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Continuation.ExceptionalReading TDCSG.Continuation
for f in TDCSG/Continuation/ExceptionalReading*.lean; do lake env lean "$f" || exit; done
lake env lean scripts/continuation/ExceptionalReading.lean
lake env lean --run scripts/plates/SeparationPlate.lean --check
lake env lean scripts/reviews/PrimeReadingsReview.lean
```

The five source files elaborated individually, the downstream imports and
examples passed, and the plate replay matched the SVG byte for byte. I
rendered and inspected the SVG. The reviewed declarations use only
`propext`, `Classical.choice` and `Quot.sound`.

The coefficient argument transfers a finite observation bound to an
order-of-vanishing bound. At fixed levels, if the Taylor coefficients of
two real readings agree through degree $N+M-1$ at the same interior
weight, the comparison polynomial has a root of multiplicity at least
$N+M$, unless it vanishes identically. This is a written consequence of
the degree bound. A Lean statement for derivatives and a sharper order for
specific pairs remain to be checked. For the pair checked here a first
derivative already distinguishes the readings at each tie.
