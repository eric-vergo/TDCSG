# Simultaneous steering at every nonzero logistic width

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let the left center be $0$ and the right center be $1$. The left turn
profile $f$ is continuous, injective on positive radii, and satisfies
$0<|f(r)|<1/2$ there. At the right center use the signed squared-radius
logistic profile

$$
g(r)=\frac{s}{n[1+\exp((r^2-R^2)/h)]},\qquad |s|=1,\quad n\ge2,\quad h\ne0.
$$

A common forward word can send any finite tuple of distinct seeds
arbitrarily close to any prescribed target tuple. Both centers may
occur among the seeds, and each profile can have its own sign and
nonzero width in the two-logistic specialization. The Lean declarations
are `irrationalAccess_logistic`, `denseRange_forwardWord_logistic`,
and `denseRange_forwardWord_logistic_sq_radius`.
[Lean access and density](../../TDCSG/Smoothing/SigmoidAccess.lean)

## Eight readings after entry

One-point density reaches a nonempty open set of points $z$ with radius
different from zero and one. The left phase $\xi$ avoids orders up to
twelve, and the opposite radii at $\xi^3 z$ and $\xi^4 z$ differ.
To see nonemptiness, choose a radius $r∈[2,3]$ with an
irrational left turn, and take $z=r/\xi^3$. The third left image is $r$
and the fourth is $\xi r$, strictly farther from the opposite center.
The left turn at entry may already be irrational. Otherwise $\xi$ is a
root of unity with cyclotomic degree greater than four. A rational
relation among $1,u,u^2$, for $u=2\operatorname{Re}\xi$, would give a
relation among the first five powers of $\xi$ after multiplication by
$\xi^2$. Those five powers are rationally independent.
[`exists_open_region`](../../TDCSG/Smoothing/SigmoidAccessArithmetic.lean),
[`linearIndependent_trace`](../../TDCSG/Smoothing/SigmoidAccess.lean)

Write $r_j=|\xi^jz-1|$ and $a_j=(r_{j+1}^2-r_j^2)/h$. If the eight
opposite logistic readings were all rational, solving the logistic
formula for its exponential and taking consecutive ratios would make
each $\exp(a_j)$ rational for $0\le j\le6$. The opposite squared radius
is a constant plus a first angular harmonic, giving

$$
u a_{j+1}=a_j+a_{j+2}.
$$

Consequently $\exp(a_3u^k)$ is rational for $k=0,1,2,3$. Replacing
$a_3$ by $|a_3|$ has the effect of taking reciprocals when $a_3<0$.
Since $a_3\ne0$, the real six-exponentials irrationality theorem
contradicts these four rational values. Thus at most seven consecutive
left moves after entry suffice. Entry itself uses qualitative
one-point density. The finite reading lemma also accepts any nonzero
rational multiplier $s$.
[Lean arithmetic and recurrence](../../TDCSG/Smoothing/SigmoidAccessArithmetic.lean),
[Lean four-power obstruction](../../TDCSG/Physics/ExponentialGramSix.lean),
[Waldschmidt's irrationality theorem](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SixExponentialsIrrationality.pdf)

## Pointwise density and sequential limits

The existing coordinate-sweep argument turns one-point irrational
access into simultaneous density. The finite test also gives
`denseRange_forwardWord_logistic_pointwise` on $\mathbb C\to\mathbb C$ because a basic product neighborhood specifies
only finitely many distinct inputs. This is the topology of pointwise convergence.
[Coordinate sweep](../../TDCSG/Smoothing/SigmoidSweepDensity.lean),
[Pointwise density](../../TDCSG/Smoothing/SigmoidAccess.lean)

Every word for measurable profiles preserves planar area. For any
sequence of such maps $F_n$, the set eventually mapped into an open
set $U$ is an increasing union of the sets
$\bigcap_{n\ge m} F_n^{-1}(U)$. Each is contained in $F_m^{-1}(U)$,
so the union has area at most that of $U$. By outer regularity at a
singleton, the points where $F_n(x)$ tends to one prescribed value
have area zero. In particular every constant map lies outside the
sequential closure of the word maps and belongs to their
closure in the pointwise topology.
[Area invariance](../../TDCSG/Smoothing/Invariant.lean),
[Sequential obstruction](../../scripts/smoothing/SigmoidAccess.lean)

## Replay

Run `lake build TDCSG.Smoothing.SigmoidAccess TDCSG` and
`lake env lean scripts/smoothing/SigmoidAccess.lean`. The script imports `TDCSG`
and checks the eight-reading theorem at a primitive order-thirteen
phase with rational multiplier $3/7$ and width $-\sqrt2$. It tests one
word steering $(0,1,2)$ near $(10,-10,10i)$, the diagonal obstruction
for repeated seeds, the constant reading at zero width, and the
sequential obstruction. The axiom checks report only `propext`,
`Classical.choice`, and `Quot.sound`.
[Downstream checks](../../scripts/smoothing/SigmoidAccess.lean)
