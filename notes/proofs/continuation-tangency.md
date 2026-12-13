# Two circular disks with a missed infimum

Authors Eric Vergo and OpenAI GPT-6.3 Astra

Take two turns and their inverses. A step costs the distance to its centre.
Use the following data in the complex plane.

    A(z) = q z,             q = (−399 + 40i)/401
    B(z) = 1 + b(z − 1),   b = (1 + i)/√2
    x = −1/10,             j = q³
    T(z) = z + (b⁻¹ − 1)(q − j)

The infimum over words realizing T globally and the infimum over words
sending x to T(x) both equal 9/10. Neither is attained. The witnesses can
all be chosen with every prefix image of x in the open ball of radius 2
about zero. Conjugating by z ↦ 2z − 1 gives centres −1 and 1 and doubles
every price. This is an arbitrary-angle example. B has order eight and A
has infinite order, leaving the two finite-order rotation question open.

## Why the threshold fails

The unit q cannot be a root of unity, since then q + q⁻¹ = −798/401 would
be a rational algebraic integer. Thus its integer powers are dense on the
unit circle and never equal −1. The circle of radius 1/10 about zero meets
the closed right disk of radius 9/10 only at 1/10. Starting at x, every
left word misses that contact. Therefore every threshold path consists of
left steps and stays on the seed circle. The calculation below gives
|T(x)| > 1/10.

## Why every larger radius works

Write Hᵤ(z) = u + b(z − u). For u = qᵏ, perform A⁻ᵏ, B, Aᵏ in that order.
This realizes Hᵤ, and using B⁻¹ realizes its inverse. Each block costs at
most the maximum of the input norm, the output norm and the distance from
the input to u. Now execute

    Hᵤ, Hⱼ⁻¹, H_q, Hᵤ⁻¹.

A pair Hᵥ followed by Hₜ⁻¹ translates by (b⁻¹ − 1)(v − t). The two pairs
therefore realize exactly T for every u. Put

    P = Hᵤ(x),    M = x + (b⁻¹ − 1)(u − j),
    Y = T(x),     R = Hᵤ(Y) = P + (1 − b)(q − j).

At the trial centre u = −1 the squared tests are as follows, rounded here
to four decimals.

| Block | Squared distance to centre | Squared output norm |
| --- | ---: | ---: |
| First | 0.8100 | 0.5372 |
| Second | 0.4666 | 0.1014 |
| Third | 0.4893 | 0.6323 |
| Fourth | 0.6053 | 0.0586 |

For the exact check substitute j = (−61605999 + 19040120i)/64481201.
Square the norms of x − u, P, P − j, M, M − q, R, Y − u and Y.
The last turn preserves distance to u. Reducing (√2)² to 2 leaves affine
expressions in √2. The first square equals 81/100. The bounds
141/100 < √2 < 142/100 give all seven others strictly below 81/100
and the last strictly above 1/100.

For any s > 9/10 these finitely many strict tests persist near −1.
Density supplies u = qᵏ there. Using min(s, 1) for the bound keeps every
step inside one of the two unit disks, including its output.

[The Lean proof](../../TDCSG/Continuation/Tangent.lean) includes the
bounded witnesses and both infima. [The path check](../../TDCSG/Continuation/TangentPath.lean)
uses exact inequalities.

## Finite-order generators allowing reflections

Replace A and its inverse by z ↦ conjugate(z) and z ↦ q conjugate(z),
both priced at |z|. Each is an involution. Their two possible compositions
realize A and A⁻¹ at exactly the original cost, since the intermediate
reflection preserves the norm. On the real seed their action on qᵏx changes
k to −k or 1 − k. Thus the closed obstruction, the two missed infima and
the uniform bound on prefix images persist. All four generators have finite
order. Two reverse orientation.

[TangentReflections.lean](../../TDCSG/Continuation/TangentReflections.lean)
proves these claims for the reflected system.
