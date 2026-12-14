# Cyclotomic heights and escape from the overlap

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## The overlap bound

For every equal order $n\ge8$, every seed in the closed overlap of the
radius-$1.98$ disks has infinite orbit. This includes seeds on either rim.
The equivalence `allInfinite_overlap_iff` extends the conclusion to every
larger radius. The bound at nine and eleven leaves both exact overlap
thresholds open. In [`Height.lean`](../../TDCSG/Supercritical/Height.lean), the
combined result is `TDCSG.Supercritical.Height.overlap_le_of_eight_le`.

The exact overlap radii at [eight](../../TDCSG/Supercritical/EightCoverExact.lean),
[ten](../../TDCSG/Supercritical/TenCoverExact.lean) and
[twelve](../../TDCSG/Supercritical/TwelveCoverExact.lean) are all below
$1.98$. The [small-order certificates](supercritical-height-small.md) cover
nine and eleven. The Galois conjugation argument below covers every order
from thirteen on and is formalized in
[`HeightLarge.lean`](../../TDCSG/Supercritical/HeightLarge.lean).

## Two charts and a finite maximum

[HeightBasic](../../TDCSG/Supercritical/HeightBasic.lean) assigns the chart
coordinate $y$ to the physical point $c(1-y)$ at centre $c=\pm1$.
For any $u^n=1$, turn by $u^{-1}$ at $c$, then by $u$ at $-c$.
The intermediate point has offset $cu^{-1}(2u-y)$ from $-c$. The final
point is $-c(1-(2u-y))$. Both turns are legal once the input and output
coordinates have norm at most $1.98$. This includes the equality cases.

In a finite orbit take both charts, retaining the coordinates with
$0.05\le |y|\le1.98$. This finite set is nonempty since the seed lies
in both disks and its two distances to the centres sum to at least two.
It is closed under every switch $y\mapsto 2u-y$ that stays in the annulus.
Thus the absolute value of any real additive height attains a maximum.
The lemma `overlap_le` asks for a larger value in every such invariant set.

## A height with a choice of signs

[HeightEmbedding](../../TDCSG/Supercritical/HeightEmbedding.lean) uses
$\omega=\exp(-2\pi i/n)$, the clockwise primitive root. For $k$ coprime
to $n$, the minimal polynomials of $\omega$ and $\omega^k$ over the
rationals coincide. The embedding $\omega\mapsto\omega^k$ therefore
extends to a rational linear map $F$ on all of $\mathbb C$. Only its
values on roots of unity and its additivity enter the argument.
No continuity assumption on the extension is needed.

Write $w=\omega^k$. For odd $n$, take $k=(n-1)/2$. If four divides
$n$, take $k=n/2-1$. For $n\equiv2\pmod4$ other than fourteen, take
$k=n/2-2$. Then $3n<8k$ and $2k<n$, so $\Re w<0<\Re(w^2)$.
At fourteen take $k=3$, giving $0<\Re w<1/2$ and $\Re(w^2)<0$.

[HeightSigns](../../TDCSG/Supercritical/HeightSigns.lean) works for
every nonzero multiplier $z$. Two adjacent projections cannot both vanish
because $w$ is nonreal. The identity

$$
\Re(zw)+\Re(zw^{-1})=2\Re(w)\Re(z)
$$

gives a positive projection among three consecutive powers when
$\Re(w)<0$. Its analogue for $w^2$ gives a positive projection among
the four offsets $\pm1,\pm2$ whenever $\Re(w)$ and $\Re(w^2)$ have
opposite signs. At fourteen, applying the identity at the two interior
positions of four consecutive powers and adding shows that all four
projections cannot be nonpositive. Indeed the sum of the two interior
projections would be strictly negative and at least its product with
$2\Re(w)<1$.

## Physical directions

[HeightAngles](../../TDCSG/Supercritical/HeightAngles.lean) computes
the squared output norm for a direction at signed angle $t$ from $y$.
It is $4+d^2-4d\cos t$, where $d=|y|$. If $2°\le |t|\le58°$, the
lower bound follows by completing the square and using
$\sin |t|\ge0.03$. For the upper bound use $\cos t\ge0.51$ and
the chord bound between $d=0.05$ and $d=1.98$.

[HeightStep](../../TDCSG/Supercritical/HeightStep.lean) chooses the powers
in that angular interval.

* From order twenty on, target a thirty-degree offset. The nearest
  power and its neighbours differ from the target by at most $27°$.
* At orders thirteen through nineteen, target the direction of $y$.
  For an error below two degrees use the four offsets $\pm1,\pm2$.
  Otherwise use the nearest power and both neighbours. At fourteen
  add the next power on the side toward the target. This supplies
  four consecutive powers while the largest deviation stays below $58°$.

The theorem `positive_step` produces a legal $u$ with
$\Re(zu^k)>0$ for every nonzero $z$. In the final argument choose
$z=1$ if $H(y)=\Re F(y)\le0$, and $z=-1$ otherwise. Then
$H(2u-y)=2\Re(u^k)-H(y)$ has strictly larger absolute value,
contradicting maximality.

## The exact equal-order density thresholds

On the closed union, the threshold for all orbits to be infinite is
$T_n=\max(2,U_n)$. The height bound places $U_n$ below two for every $n\ge8$,
so $T_n=2$ at all of these orders. Together with the exact results at
[five](../../TDCSG/Supercritical/FiveExact.lean) and
[seven](../../TDCSG/Supercritical/SevenExact.lean), this gives

| Admissible equal order $n$ | $T_n$ |
|---|---|
| $5$ | $2\sqrt{4-\sqrt5}$ |
| $7$ | $\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$ |
| $n\ge8$ | $2$ |

For the closed action and any positive radius, both existence of a dense
orbit and density of every orbit hold exactly at $r\ge T_n$. The criterion
holds when the seeds range over the closed union, open union or closed
overlap. In each case density is in the whole closed union.
[`Height.lean`](../../TDCSG/Supercritical/Height.lean) gives
`superRadius_eq_of_admissible_equal` and `density_iff_of_admissible_equal`.
At $n\ge8$ the endpoint follows from
[`AnnulusDensity.lean`](../../TDCSG/Supercritical/AnnulusDensity.lean).

For strict disk tests at $n\ge8$ and $r=2$, every seed of the open union other
than the two centres has orbit closure equal to the closed union. Each centre
is fixed by its own rotation and sits on the other disk's rim, so its strict
orbit is a singleton. Every point outside the open union also has a
singleton strict orbit. See `closure_strictOrbit_two_of_eight_le` and
[`AnnulusStrict.lean`](../../TDCSG/Supercritical/AnnulusStrict.lean).

## Consequences for one-register codes

For a nontrivial alphabet admitting an embedding into $\mathbb C$, a spin
code in the first moving-frame line exists precisely at $0<r<T_n$ at
every admissible equal order. At eight and above, closed-orbit density at
two gives point separation at the endpoint, including at the centres.
Signature projections extend the obstruction to arbitrary square-summable
columns. The small orders use their own endpoint separation results. See `SpinKL.existsCode_iff_of_admissible_equal` in
[`HeightConsequences.lean`](../../TDCSG/Walls/HeightConsequences.lean) and the
[spin proof](walls-spin-kl.md).

For phase-free permutation errors at equal orders from eight on, codes
exist below two for every alphabet that embeds into the plane. For any
nontrivial alphabet the obstruction holds from $4900$, obtained by
substituting $T_n=2$ into $100(\lceil4(T_n+10)\rceil+1)$.
The arbitrary-superposition threshold within that range remains open
in general. At ten, a separate result gives the obstruction from forty,
leaving $2\le r<40$ open. See `PermutationKL.existsCode_of_eight_le` and
`PermutationKL.not_existsCode_of_eight_le` in
[`HeightConsequences.lean`](../../TDCSG/Walls/HeightConsequences.lean) and the
[stabilizer-suborbit proof](../../TDCSG/Walls/PairGeneralInfinite.lean).
The [independent review](referee-report-supercritical-height.md)
records the public checks.
