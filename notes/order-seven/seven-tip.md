# Infinite order-seven orbit closures avoid the critical crossings

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $R=r_c(7)$ and let $y$ be either intersection of the circles of radius
$R$ about $-1$ and $1$. At any equal-disk radius $s$, a seed $p$ has a
finite orbit whenever
$$
s+|p-y|\le 1.71.
$$
Every point in the closure of an infinite orbit at $s$ satisfies the
strict reverse inequality. In particular, for $s\le 1.7$ the closed ball
of radius $0.01$ about either crossing misses every infinite orbit closure.
At $s=R$, the bound $R\le 1.623576492$ puts every such limit point more
than $0.086423508$ from each crossing.
[Orbit exclusion](../../TDCSG/CriticalRadius/SevenTipOrbit.lean) ·
[Order-seven upper bound](../../TDCSG/CriticalRadius/SevenChordCopy.lean) ·
[Close-pair construction](seven-close-pair.md)

## Locating the two crossings

Write $\zeta=\exp(2\pi i/7)$ and put
$$
T=\tfrac45(\zeta-\zeta^6)=\tfrac85 i\sin(2\pi/7).
$$
The branching bound gives $R>|2-\overline\zeta|$, whose square is
$5-4\operatorname{Re}\zeta>2.5$. Subtracting the two circle equations
gives $\operatorname{Re}y=0$, so $(\operatorname{Im}y)^2=R^2-1$.
The lower and upper bounds on $R$ imply
$1.22\le|\operatorname{Im}y|\le 1.28$.
The certified bounds on $\operatorname{Re}\zeta$, together with
$|\zeta|=1$ and $\operatorname{Im}\zeta>0$, give
$1.249\le\operatorname{Im}T\le 1.251$. Thus the upper crossing is
within $0.04$ of $T$ and the lower one within $0.04$ of $-T$.
[Branching bound](../../TDCSG/CriticalRadius/LensCycles.lean) ·
[Seventh-root bounds](../../TDCSG/CriticalRadius/SevenUpper.lean)

## A finite set of switch states

An infinite physical orbit gives a normalized switch walk with infinitely
many distinct pulled-back centres $a_i$. Its first centre equals its
physical label $c_0\in\{-1,1\}$, and $|p-a_i|\le s$ for every $i$.
At the upper crossing the assumed bound gives
$$
|a_i-T|\le s+|p-y|+|y-T|\le 1.75.
$$
At the lower crossing, negating both the pulled-back centres and the
physical labels gives the same bound and preserves the switch equations.
[Normalized switch walks](../../TDCSG/CriticalRadius/SwitchWalk.lean)

A state records $c_i$ and the six integer coefficients of $5(a_i-T)$
in the basis $\zeta,\ldots,\zeta^6$. The switch to a label $d$ in
direction $k$ adds $5(d-c_i)\zeta^k$ to this offset. For direction
zero, $1=-(\zeta+\cdots+\zeta^6)$ gives the required coefficients.
The certificate lists 28 states including both initial states. For
each state it checks both possible labels and all seven directions.
Every successor outside the list has an integer lower bound on
$10000\,|5(a_{i+1}-T)|^2$ strictly greater than
$10000(5\cdot 7/4)^2=765625$. That successor cannot occur in the
walk. Induction confines the walk to the list, contradicting infinite
range. Closedness of the set of seeds with infinite orbit then gives
the assertion for orbit closures.
[Finite certificate](../../TDCSG/CriticalRadius/SevenTip.lean) ·
[Integer lower bounds](../../TDCSG/CriticalRadius/SevenOffsetBounds.lean) ·
[Closedness](../../TDCSG/CriticalRadius/Attainment.lean)

## Scope of the pair criterion

The [algebraic pair criterion](../critical-radius/width-contacts.md#pairs-of-circle-points-and-an-orbit-closure-application)
applies to a seed with infinite orbit at $R$ when the seed lacks a small
frame basis at some $s\ge R$. For the two physical centres, the
criterion also requires a critical crossing in that seed's orbit
closure at $s$. Infinitude persists as the radius increases, so the
exclusion forces $s>1.71$ for any such witness. This rules out the
critical orbit closure itself, independently of the small frame basis
condition. The criterion still requires a witness at a larger radius.
[Orbit-closure pair criterion](../../TDCSG/Family/PairContacts.lean)
