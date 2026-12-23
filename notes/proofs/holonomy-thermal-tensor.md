# How many parallel logistic readings does a periodic kernel need?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At block length eight the kernel $x/(1+x^8)$ takes **eight** factors
from two normalized disk readings. Give the observer access to a
quarter turn of the slow ray formula and **five** factors suffice.
No other pair of positive real inverse widths matches either optimum.
The extra information comes from a second pole of the slow reading.

## Statement and scope

Fix even $m\ge2$, put $x=e^{-u}$ for $u>0$, and prescribe
$$
 p(X)=\sum_{j=1}^{m-1}c_j X^j,\qquad
 F(x)=\frac{p(x)}{1+x^m}.
$$
A sensor of inverse width $a>0$ supplies the scalar
$U_a=x^a/(1+x^a)$. Its optional reverse reading supplies
$W_a=\rho x^a/(1+\rho x^a)$ for $0<\rho<1$. The two inverse
widths are sorted $a\le b$. The fast reverse gain $\tau$ may differ
from $\rho$. Setting a gain to zero disables that direction.

A degree budget $k$ allows a finite linear combination of products
of at most $k$ observations on separate copies of the same input.
This is a linear functional on the tensor of augmented observations
$(1,U_a,W_a,U_b,W_b)^{\otimes k}$. Repetitions are allowed. Constants
cost zero. The cost measures total degree, independently of the number
of terms, cut ranks and physical word lengths. Coefficients of the
detector are complex constants. Dividing by a variable observation
would change the problem.

The [Lean entry point](../../TDCSG/Continuation/ThermalTensor.lean)
uses namespace `TDCSG.Continuation.ThermalTensor`. The following
statements are proved there and in its imports.

1. For real $c_j\ge0$ and $c_1>0$, the minimum over two positive real
   inverse widths is $m$ with plain observations, and $m/2+1$ with a
   reverse slow observation. The sorted pair attaining either bound
   is uniquely $1,m$. The fast reverse observation is optional.
   See `plain_optimal`, `quarter_optimal` and `disk_optimal`.
2. For arbitrary complex entries assume $c_1\ne0$ and
   $p(e^{i\pi/m})\ne0$. Put $D=(1+X)(1+\rho X)$ and $s=\deg D$.
   The minimum is the first $d+1$ such that
   $$
      [X^j]pD^d=0\qquad (sd<j<m).
   $$
   Again only $1,m$ attain it. This covers cancellation in either
   direction set. See `optimal_iff` and `no_constant`.
3. Under the same complex hypotheses, the pairs working at **some**
   finite degree are precisely $a=1/h$, $b=mn$ with $h\ge1$ integral
   and $n$ positive odd. For the exact degree there, apply the same
   coefficient test with $M=mhn$ in place of $m$ and
   $$
     q(Y)=p(Y^h)\frac{1+Y^M}{1+Y^{mh}}
   $$
   in place of $p$. This quotient is a polynomial because $n$ is odd.
   See `feasible` and `reduced_gap`.

For a fixed canonical pair the coefficient test for budget $d+1$
requires neither $c_1\ne0$ nor a genuine pole. It holds even with
a constant term. The test applies on **any infinite set avoiding
the denominators**. For arbitrary real rates the Lean model requires
agreement for all positive $u$. One point alone always allows a
constant detector.

## Disk and ray measurements

The [disk marking](../../TDCSG/Continuation/ThermalCoverDisk.lean)
takes centres $c\pm de/2$, $|e|=1$, common radius $R>0$ and
$d^2/4\le R^2$. At the same point
$c+ie\sqrt{R^2-d^2/4+u}$ the squared distances to both centres are
$R^2+u$. The theorem `physical` identifies the normalized
`Smoothing.logisticTurns` at width $1/a$ with $U_a$. Signed turn
size has been divided out. Use the two signs of $d$ for the two
distance measurements.

Extend the distance variable along a chosen ray by
$$
 L_a(z)=\frac{\exp[-a(z^2-R^2)]}{1+\exp[-a(z^2-R^2)]}.
$$
For real $r$ with $r^2=R^2+u$, `quarter_ray` gives
$$
   1-L_a(ir)=\frac{\rho e^{-au}}{1+\rho e^{-au}},
   \qquad \rho=e^{-2R^2a}.
$$
Complementation is affine and costs no extra degree. Rotation of a
real physical point about its own centre preserves its distance.
The reverse reading requires the chosen meromorphic extension in
the **ray coordinate**. The result is conditional on access to
these readings. The existence of a legal path supplying them,
a simultaneous atlas of centres and the elimination of any further
directions are separate questions. The
[thermal cover](holonomy-thermal-cover.md) studies transport of
inverse germs and counts available branches, a different resource.

The theorem `hasSum_target` identifies the observed analytic
function on $|x|<1$ by geometric summation,
$$
 F(x)=\sum_{j\ge0}(-1)^{\lfloor j/m\rfloor}c_{j\bmod m}x^j,
 \qquad c_0=0 .
$$
The table is supplied. A normalized row of odd period $N$ cannot
occur in this model. Its entry at $1+Nm$ would both agree with
and negate its first entry (`no_odd_period`). In particular the
complete multiplication test for a regular odd prime polygon
uses a different family of kernels.

## The coefficient test

Write $U=U_1$, $W=W_1$, $V=U_m$, $T=W_m$ and
$B=(1+X^m)(1+\tau X^m)$. At $0\le\rho,\tau<1$ the slow and fast
denominators are coprime because the slow poles are real negative
and $m$ is even. The more general `reads_iff` allows complex
$\rho,\tau$ assuming $\rho\ne1$ and coprimality.

For the lower bound, [clearing the denominator](../../TDCSG/Continuation/ThermalTensorBasic.lean)
of any degree-$k$ readout gives
$$
    (DB)^k F=P B^k+X^m D Q,\qquad \deg P\le sk .
$$
An induction uses the actual scalar readings, with addition and
multiplication. Each term using a fast factor supplies $X^m$ in
its numerator and leaves at least one slow denominator unused.
After clearing, agreement on infinitely many regular points gives a
polynomial identity. Put $k=d+1$. Since $1+X^m$ divides $B$,
the left side is divisible by $D$. Coprimality forces $P=DA$
with $\deg A\le sd$. Cancel $D$ and reduce modulo $X^m$ to get
$A\equiv pD^d$. This gives every required zero coefficient even
if $T$ is available.

For [synthesis](../../TDCSG/Continuation/ThermalTensorSynthesis.lean)
use
$$
 J=\frac{U-W}{1-\rho}=\frac X D,\qquad
 1-U-\rho J=\frac1D,\qquad U-J=\frac{\rho X^2}D .
$$
At $\rho=0$ only the first two formulas are needed. Products give
all $X^j/D^d$ for $0\le j\le sd$. Split $pD^d=A+X^m H$ with
$\deg A<m$. The gap gives $\deg A\le sd$ and $\deg p<m$ gives
$\deg H\le sd$. Thus
$$
 F=(1-V)\frac A{D^d}+V\frac H{D^d}
$$
uses only the indicated products. For positive tables and $sd+1<m$
the coefficient at $sd+1$ is positive from the $c_1$ term alone.
The [positivity argument](../../TDCSG/Continuation/ThermalTensorSharp.lean)
also allows arbitrary imaginary parts and tracks a positive interval
below a cutoff. The first admissible $d$ is $m-1$ for $s=1$ and
$m/2$ for $s=2$.

## Why moving the widths cannot improve the answer

The [frequency calculation](../../TDCSG/Continuation/ThermalTensorFrequency.lean)
represents finite exponential sums in the additive monoid algebra
of real rates. Evaluation at $z$ sends rate $w$ to $e^{wz}$.
Equality at $z=-u$ for positive $u$ implies formal equality. Already
$u=1,2,\ldots$ suffices by linear independence of distinct exponential
sequences on the natural numbers. Clearing the readout denominators
gives a numerator and a denominator supported on $ja+kb$,
$j,k\ge0$, with denominator constant term one. Comparing frequency one
forces $1=ja+kb$.

Now evaluate the cleared identity at $z=i\pi/m$. A nonzero
$p(e^z)$ forces a sensor pole. A gain below one cannot supply it,
so one rate is an odd positive multiple of $m$. This rate exceeds
one and cannot contribute to the first frequency, forcing the
other to be $1/h$. For a real positive table the pole survives
because all $\sin(j\pi/m)$, $1\le j<m$, are positive
([`Positive.pole`](../../TDCSG/Continuation/ThermalTensorOptimal.lean)).
The [rescaling proof](../../TDCSG/Continuation/ThermalTensorWidths.lean)
uses $Y=e^{-u/h}$ and obtains the block $q$ and fast frequency $M$
above. It proves $\deg q<M$ and preserves the exact degree budget.

For [uniqueness with cancellations](../../TDCSG/Continuation/ThermalTensorRigidity.lean)
it suffices to treat budgets $d+1$ with $sd\le m$, since the
canonical construction always fits one such budget. Set $E=D^d$.
The gap test at the rescaled pair gives
$$
 qE\equiv A\pmod{Y^M},\qquad\deg A\le\deg E=sd .
$$
If $h>1$, take a primitive $h$-th root $\zeta$. The polynomial $q$
is invariant under $Y\mapsto\zeta Y$. Therefore
$A(Y)E(\zeta Y)-A(\zeta Y)E(Y)$ is divisible by $Y^M$. It has
degree at most $2m$, and its coefficient of $Y^{2m}$ cancels
because each product contributes $\zeta^m A_m E_m$. Thus it
vanishes even at the boundary $M=2m$. The poles of $1/E$ are
negative real, disjoint from their nontrivial rotation. Hence
$E$ divides $A$, and $A/E$ is constant. Coprimality with $Y$
then forces $q$ to be constant, contrary to $[Y^h]q=c_1\ne0$.

So $h=1$. If $n>1$ then $M\ge3m$. Now $pE-A(1+Y^m)$ is divisible
by $Y^M$ and has degree at most $2m$. Its vanishing contradicts
the genuine pole at $e^{i\pi/m}$. This also proves uniqueness
when the complex table attains its optimum by cancellation.

## Checks and next test

Build the [module](../../TDCSG/Continuation/ThermalTensor.lean) and
run the [downstream examples](../../scripts/continuation/ThermalTensor.lean).

```sh
lake build TDCSG.Continuation.ThermalTensor
lake env lean scripts/continuation/ThermalTensor.lean
```

The examples check both optima at eight, exclude rate $24$ at the
quarter-turn budget, exclude rate $16$ at every degree with slow rate
one, and show that $(1/2,4)$ costs eight plain factors for block $X$
at length four. At that same length $X-X^3$ needs three plain
factors. The table $X-X^3/2$ works in two factors with reverse gain
$1/2$. The examples also check the single-mark exception, an odd
period obstruction and the axioms of the main theorems.

The exact inverse uses $(1-\rho)^{-1}$ and $\rho^{-1}$. Near either
endpoint the degree reduction can hide large coefficients. A useful
next test is the smallest coefficient norm of a degree-optimal
detector under perturbation of the gain on a fixed exterior interval.
