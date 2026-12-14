# First escape from a finite hard orbit

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Twists](../smoothing.md) · [Forward words](../../TDCSG/Smoothing/Separation.lean) ·
[Escape law](../../TDCSG/Smoothing/Escape.lean) ·
[Profile instances](../../TDCSG/Smoothing/EscapeProfiles.lean)

## Logarithmic rate (Lean)

Use centres $0,1$ and a seed $p$ with finite hard forward orbit $F$.
Write $L_h$ for the shortest forward word ending outside the union of
open $\epsilon$-balls about $F$. Fix $\epsilon>0$ sufficiently small
**before** taking $h\downarrow0$. Then
$$
 h\log L_h\longrightarrow D,\qquad
 D=\min_{x\in F,\ i\in\{0,1\},\ x\ne i}
 m_i\left||x-i|^2-R_i^2\right|,
$$
provided $D>0$. Use $m_i=1$ for logistic activation and $2$ for
$3s^2-2s^3$ in the logistic coordinate $s$. Signs, positive integer
orders, radii and choices of activation can differ. The formulas in
Lean use $R_i^2$, so negative radius parameters have the same effect
as their absolute values. A zero radius is allowed. The hard test
includes equality.

Import `TDCSG.Smoothing.EscapeProfiles` and open
`TDCSG.Smoothing.Escape`. Supply `profiles` with finiteness and
`Minimum`, a positive least value with its witness. The test set is
finite and nonempty since $p$ differs from at least one centre.
`Law` includes eventual existence of an exiting word so that the natural
infimum in the limit is attained. The theorem needs no density result.
For instance, use $p=0$, a logistic positive half-turn of radius two
at zero and a negative cubic third-turn of radius $1/2$ at one.
Here $F=\{0\}$ and $D=3/2$. The central test contributes nothing.
For a nonempty prefix, start at one, use a positive logistic half-turn
of radius three at zero and a negative cubic full turn of radius one
at one. The hard orbit is $\{1,-1\}$. The first letter at zero reaches
$-1$, where the letter at one has weighted gap $2(4-1)=6$, below
the gap $9-1=8$ of the half-turn. The exponent is six even though
the full turn is the identity everywhere in the hard action.

More generally `Tail` requires an eventually fixed sign of the nonzero
turn error and $h\log|g_h(r')-f(r)|\to-d$ jointly as $h\downarrow0$
and $r'\to r$. The reference angle is frozen at the hard site.
`Barrier` asks for $d\ge D$ at every noncentral test, with equality
somewhere of finite hard order. These hypotheses allow different
exponents on the two sides. For the two named profiles put
$u=\exp(-g/h)$ with $g$ the positive squared-radius gap. The magnitude
of the error in activation is respectively
$u/(1+u)$ and $u^2(3+u)/(1+u)^3$ on either side. Factoring off the
exponential leaves a positive continuous factor at zero.

* `replay` compares one step with the hard isometry at the reference
  site. The discrepancy increases by at most the original arm length
  times $2\pi$ times the absolute turn error. At the centre it is
  preserved exactly. For $a<b<D$ choose a uniform tracking radius
  giving step error at most $e^{-b/h}$. Every prefix up to length
  $e^{a/h}$ then has discrepancy at most $e^{(a-b)/h}$ for small $h$.
  This proves `lower` even for words chosen adaptively.
* `witness` follows a fixed legal prefix to a minimizing test. Write
  $u_h$ for the absolute turn error there on the replayed path, $n$
  for a hard period and $\sigma$ for the error sign. Repeat that
  letter $n\lfloor t/(nu_h)\rfloor$ times. Its radius stays constant.
  The residual tends to $\sigma t$ turns. Some $0<t<1$ places the
  limiting point outside the finite set since the arm is nonzero.
  The total length times $u_h$ tends to $t$. This proves the upper
  bound in `law` without negative powers or simultaneous recurrence.

If the activation is exactly constant on both sides outside a shrinking
transition zone, a fixed off-rim finite orbit can stay fixed as a set
forever. At a noncentral rim the symmetric profiles give half the hard
turn and the positive-gap argument fails. The limit does not give a
width-uniform density or pair separation budget.

## A tied exterior pair (written proof)

In this section take $p=1/2+iy$, $y>0$, $r=|p|$,
$g=r^2-R^2>0$ and identical counterclockwise profiles of order $n$.
The hard orbit is a singleton. Use radians and set
$$
 (m,a)=(1,1)\text{ or }(2,3),\quad
 \omega=2\pi a/n,\quad \lambda=\omega e^{-mg/h},\quad
 c=2my,\quad \theta_*=2\arcsin(\epsilon/(2r)).
$$
Choose $\epsilon$ small enough that on a slightly larger ball the imaginary
part exceeds $y/2$ and both gaps exceed some $g_0>0$. The shortest forward
exit satisfies the two-term estimate
$$
 \boxed{\lambda L_h=\frac h c\left(\log\frac{c\theta_*}{h}+1+o(1)\right).}
$$

Track cumulative angles $A$ about one and $B$ about zero. Write
$\Delta_i=|z-i|^2-r^2$. On an arc about one,
$d\Delta_0=-2\operatorname{Im}(z)\,dA$ and $d\Delta_1=0$.
On an arc about zero, $d\Delta_1=2\operatorname{Im}(z)\,dB$ and
$d\Delta_0=0$. Each step up through first exit is exponentially
small, so its entire arc stays in the larger ball. On the arc the
acting radius is constant. The scaled cost, meaning $\lambda$ times
the number of letters, is therefore
$$
 (1+O(e^{-g_0/h}))
 \left(\int e^{m\Delta_1/h}\,dA+\int e^{m\Delta_0/h}\,dB\right).
$$
This equality up to relative error uses the explicit profile factors.
The general logarithmic hypothesis alone would not give this precision.

First turn about one to $A_*=h\log(c\theta_*/h)/c$, rounding up
by at most one step. Its cost is $A_*+o(h)$. Then turn about zero
until first exit. Its required angle is $\theta_*+O(A_*)$, since
deleting the first arc changes every later position by $O(A_*)$ and
$2r\sin(B/2)$ has positive derivative at $\theta_*$. Also
$\Delta_0=-2yA_*+O(A_*^2)+O(\lambda)$. The second cost is
$h/c+o(h)$, including the last step.

Conversely restrict to first exits with scaled cost
$O(h\log(1/h))$, as supplied by this construction. Since
$\Delta_1\ge yB$, the first integral and $e^x\ge 1+x$ give
$$
 A=O(h\log(1/h)),\qquad \int B\,dA=O(h^2\log(1/h)).
$$
At each prefix $|\operatorname{Im}(z)-y|\le C(A+B)$ by arc length.
Integrating on the arcs about one gives, uniformly,
$\Delta_0=-2yA+O(h^2\log^2(1/h))$. Indeed the two contributions to
the integrated error are bounded by $C A^2$ and $C\int B\,dA$.
Thus the second integral costs
at least $B e^{-c A/h}(1-o(1))$ using final angles. Deleting all
arcs about one changes the endpoint by at most $C A$ because the remaining
rotations by their recorded angles are isometries. Hence
$B\ge\theta_*-O(A)$. The total cost is bounded below by
$$
 A+(\theta_*-o(1))e^{-cA/h}-o(h).
$$
The error terms are uniform over the restricted words. Minimizing this
expression over $A\ge0$ gives the displayed formula. In particular,
an estimate with a positive constant multiplying $e^{mg/h}$ fails.

### Numerical check of the construction

Take $y=1/2$, $R^2=3/10$, $\epsilon=1/10$, $n=5$.
For the rounded two-block word of length $N+M$ the table gives
$c\lambda(N+M)/h-\log(c\theta_*/h)$, predicted to tend to one.

| $1/h$ | Logistic | Cubic |
| ---: | ---: | ---: |
| 200 | 1.03096462 | 1.02359237 |
| 500 | 1.02113656 | 1.01434506 |
| 1000 | 1.01434506 | 1.00926309 |
| 1250 | 1.01251696 | 1.00798441 |

To reproduce, use 280 decimal digits. Divide $A_*$ by the exact
smooth step in radians and round up to $N$. Let $z$ be the result
of that block. Divide
$\arg p-\arg z+\arccos((|z|^2+r^2-\epsilon^2)/(2r|z|))$
by the smooth step at $|z|$ and round up to $M$.
The last endpoint was outside and the preceding endpoint inside in
each numerical check. These are high-precision evaluations of the
witnesses, without interval certification or a search over all words.

## Sign and gap controls (written proofs)

Allow both inverses, or just use the two forward letters consisting of
a counterclockwise turn about one and a **clockwise** turn about zero. Then
$\lambda L_h\sim 2h/c$. For the lower bound use unsigned totals
$A,B$ and stop at $A+B=h\log^2(1/h)$, truncating the last arc if
necessary. Exit requires a fixed positive total angle. Up to this stop
the scaled cost is at least
$$
 (1-o(1))\int e^{-cB/h}\,dA+ (1-o(1))\int e^{-cA/h}\,dB
$$
because the linearized gap errors are $O((A+B)^2)=o(h)$.
Write $u=(A+B)/2$, $v=(A-B)/2$, $k=c/h$. The sum of the integrals
to the stop $U$ in variable $u$ is
$$
 4\int_0^U e^{-ku}\cosh(kv)\,du+
 \frac2k\big(e^{-kU}\cosh(kv(U))-1\big).
$$
Using $\cosh\ge1$ bounds it below by $2(1-e^{-kU})/k$.
For attainment choose the accelerating signs just given. Turn at each
step about the centre with smaller unsigned total until both exceed
$2h\log(1/h)/c$. Their difference is bounded by the largest step,
exponentially small. Both gap improvements now have their favorable
linear signs, so the cost up to this stop is asymptotic to
$2\int_0^{2h\log(1/h)/c} e^{-ku}\,du$. Repeating either letter for
a bounded additional angle exits at scaled cost $O(h^2)$.

Reflection across $\operatorname{Re} z=1/2$ swaps the centres and
reverses both angular signs. It fixes the seed and exchanges the
two same-sign forward assignments. Reversing both accelerating
signs instead makes each turn slow the other.
The scaled cost then tends to $\theta_*$. One axis alone attains it.
In any first exit of bounded cost one angle must reach $\sqrt h$
first. From then on the other accrues at most
$O(\exp(-my/\sqrt h))$ more angle by its increased gap. Delete its
$o(1)$ angle as above. The surviving angle must reach at least
$\theta_*-o(1)$ and costs at least that much up to $o(1)$.

For two strictly unequal initial exterior rates $m_i g_i$, choose
the ball small enough to maintain a strict separation of rates. On
the faster time scale the slower angle is exponentially small even
for arbitrary interleaving. Thus the fast gap changes by $o(h)$ and
the fast angular speed stays within relative $o(1)$ of its original
value. The same deletion argument gives the single fast exit angle
as limiting scaled cost, with its own arm length and speed.

## Fejér and Fourier choices (written argument)

Convolve the half-circle indicator with the Fejér kernel of order
$2N$ for fixed $N\ge1$, weighting mode $j$ by $1-|j|/(2N)$.
Use $x=2s-1=\cos\theta$, then normalize the polynomial affinely
to have endpoint values zero and one. Before normalization its
derivative in $x$ is
$$
 \frac{1-(-1)^N T_{2N}(x)}{2\pi N x^2}.
$$
Indeed the angular derivative is the difference of the kernel at
$\theta+\pi/2$ and $\theta-\pi/2$, divided by $2\pi$.
Insert $\sin^2(Nt)/(2N\sin^2(t/2))$ and divide by $-\sin\theta$.
The value at zero is removable. The derivative is nonnegative and
has only finitely many zeros, so the normalization is increasing.
At either endpoint it is positive for odd $N$, and has a simple
zero for even $N$ since $T'_{2N}(1)=4N^2$. The normalized profile
has endpoint error of order one or two respectively. Polynomial
factorization therefore gives the logarithmic tail required by
`law` with $m=1$ or $2$. The first two choices are precisely the
Lean instances. Without normalization the endpoint values are
strictly interior because the kernel is positive almost everywhere.

An ordinary Fourier partial sum has different behavior. Keeping the
first two odd harmonics gives a nonconstant part proportional to
$x-T_3(x)/3=2x-4x^3/3$. Its derivative changes sign and is nonzero
at either endpoint. Affine endpoint normalization leaves overshoot
and first-order errors with reversed sign. The logarithmic argument
can still apply, while the injective-profile density criterion and
the cubic rate do not follow.

For finite readout, the lower bound gives a necessary budget whenever
two seeds' entire hard orbits stay within an insufficient separation
range with positive slack. Replay both up to every exponent below the
smaller barrier. For a matching upper bound one would need a repeated
letter producing a relative separation at the prescribed resolution.
