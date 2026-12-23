# Independent review of early principal ties and disk orders

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The arithmetic claims pass.** I inspected the definitions and proofs,
built the three leaf targets and tested the public import `TDCSG` before
reading the author scripts and guides. The [independent checks](../../scripts/reviews/ResolutionReview.lean)
are in `TDCSG.Continuation.ResolutionReview`. The axiom reports contained
at most `propext`, `Classical.choice` and `Quot.sound`.

## Endpoint and finite tests

[`PrincipalFloor.sharp`](../../TDCSG/Continuation/PrincipalFloor.lean)
requires positive levels and rows differing even up to conjugation.
Write $P_n(x)=\sum_{i\ge1,\ \gcd(i,n)=1} x^i$ and $F(x)=\sum_{j\ge0}x^{2^j}$.
The [dyadic crossing](holonomy-principal-floor.md) $t$ is the unattained
infimum of genuine ties. The independent control `bracket`
uses seven terms to prove $0.7586512733<t<0.7586512734$.
At $t$, `endpoint` separates levels two and three while two and four
agree. Their prime supports explain both outcomes by
`PrincipalFloor.principal_eq_iff`. Only `transcendental_of_mahler` needs the external
[Mahler theorem in Adamczewski, Theorem 0.1](https://ems.press/content/book-chapter-files/27395?nt=1)
as a hypothesis.

In [`Resolution.approaches_iff` and `approaches_iff_primes`](../../TDCSG/Continuation/ResolutionFamilies.lean),
the ordered pair may vary with each cutoff. `reversed` fixes the first
level at two. `fixed` rules out fixing both. The uniform necessity
estimate uses **both** $x\le19/25$ and $x-t<t^B/9$.
For $L=307444891294245705$, the product of the odd primes through 47,
`cutoff` and `gap` verify agreement with the target patterns through
52, failure at 53 and, at each tie of $L$ and four,
$$
x^{53}\le x/(1-x^2)-F(x)\le 2x^{53}/(1-x).
$$

**Prime replacement.** Let $n$ be odd, $m$ even and $L_B$ the product
of the odd primes through $B$. Suppose $L_B$ has at least as many
distinct prime factors as $n$. For any tie at $x\le19/25$,
`replacement` gives a tie of $L_B$ and two in $(t,x]$, strictly earlier
if the odd support changes. In `initial_primes`, a first differing prime
dividing $n$ alone would exceed $B$, forcing every prime of $L_B$ into
$n$ as well and contradicting the count. The opposite orientation gives
$P_{L_B}(x)<P_n(x)$ by [`First.order`](../../TDCSG/Continuation/PrincipalFloorParity.lean).
At a tie $P_n(x)=P_m(x)\le P_2(x)$, so continuity suffices.

## Two simultaneous minima

[`PriceFloor.least_max_level` and `least_max_degree`](../../TDCSG/Continuation/PriceFloor.lean)
give $L$ and $85287729364992000$ below $0.758652$. With five dividing
the first level, `forced` verifies divisibility of that level and its
rotation-field degree by the respective minima through the cutoff.
The [price certificates](continuation-price-floor.md) use $L$ and two.
`sharp_orders` attains both costs with orders $(L,5)$ and $(4,4)$.
Replacing the latter by $(8,8)$ keeps both costs and the opposite
golden tests. `sharp_admissible` verifies `Supercritical.Admissible`
for both pairs and counts five and four residues at every affine frame.

[`GoldenTwoRims`](../../TDCSG/Continuation/OpeningSynthesis.lean) uses
closed activity at each signed block, infinite endpoint range and a
phase-independent minimum. The words may change with the lower bound.
[`ncard_residues`](../../TDCSG/CriticalRadius/SpellingReductionKernel.lean)
counts unrestricted spellings of one map. It imposes no common radius.

The [disk criterion](resolution-synthesis.md) `Resolution.disk_iff`
fixes the degree ratio, with weights chosen together with the levels.
`later` gives counts $(9,4)$, ratio $2/3$, both degrees above any bound
and three further genuine ties above $4/5$ on the same levels.
`excluded` rules out second count three through $19/25$, yet `late_only`
realizes counts $(1,3)$ at equal degrees above $4/5$.
The next cost test is to compare both the level and the totient under
prime replacement at equal support size.

## Reproduction

With the public import built, I ran the following checks. The arithmetic
review of [the synthesis script](../../scripts/continuation/Resolution.lean) covers its
first eight controls.

~~~bash
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Continuation.PrincipalFloor TDCSG.Continuation.Resolution TDCSG.Continuation.PriceFloor
for f in TDCSG/Continuation/{PrincipalFloor,Resolution,PriceFloor}*.lean \
    scripts/*/{ResolutionReview,PrincipalFloor,PriceFloor,Resolution}.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done
~~~
