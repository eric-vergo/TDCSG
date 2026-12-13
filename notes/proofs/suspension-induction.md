# Induction and letter time on the two golden chords

Eric Vergo and OpenAI GPT-6.3 Astra

Use the half-open coordinate $x\in[0,1)$ and write $R_t x=\{x+t\}$. The normalized
steps of the order-five and order-ten chords are respectively
$\alpha=1/\varphi$ and $\beta=1/(\varphi+2)$. In either case the three words
change at $m(t)=(1-t)/2$ and $1-t$. Only the second cut changes the displacement
or the word length. This distinction lets us apply two-interval induction while
tracking the extra word boundary.

## Signed first returns

**Proposition.** Suppose $0<t,\sigma<1$, $1/t=a+\sigma$ with $a$ a positive
integer. Start at $tu$, $0\le u<1$. The first strictly positive returns to $[0,t)$
are as follows.

| Map | Time | Position divided by $t$ |
| --- | --- | --- |
| $R_t$ | $a+\mathbf 1_{u<\sigma}$ | $R_{-\sigma}u$ |
| $R_{-t}$ | $a+\mathbf 1_{u+\sigma\ge1}$ | $R_\sigma u$ |

Indeed in the first row the unwrapped final position equals one plus the
claimed return point. Each earlier positive iterate lies in $[t,1)$ since
it starts at least one step from zero and is at least one step below the
final position. In the second row add one to the unwrapped positions of
all positive iterates. The last is the claimed return point, and each
previous one is at least $t$ and strictly below one. This proves
minimality even at the cuts. For nested targets, each visit to the smaller
one occurs at a visit to the larger one. Summing the intervening positive
return times therefore preserves minimality, and the spatial factors multiply.

Here $1/\alpha=1+\alpha$ and $1/\beta=3+\alpha$. Each first induction gives
$R_{-\alpha}$, the next $R_\alpha$, the third $R_{-\alpha}$. Three steps
from the start have relative lengths $\alpha^3$ and $\beta\alpha^2$,
respectively. In the common golden tail each further triple contracts by
$\varphi^{-3}$ and changes the sign. Thus the scale in
[the order-five note, §6](critical-radius-n5.md) and
[the order-ten note, §7](critical-radius-n10.md) has a precise one-dimensional
interpretation. Period one for the continued fraction counts rotations up to
orientation. The signed map in these coordinates has period two in the tail.

The marks give more information. Put $v=(1+\alpha)/2$. Then
$$
m(\alpha)=\alpha^3 v,\qquad m(\beta)=\beta+\beta\alpha^2 v.
$$
The switch in order five is in the base. In order ten it is one step above
the base, since $R_\beta(\beta\alpha^2 v)=m(\beta)>\beta$. In both cases the
base coordinate is the reflected switch $1-m(\alpha)$. The order-five
intermediate normalized coordinates are $\alpha/2,1/2,v$. Reflecting the
orientation at the third step restores the switch. Reflection on the circle
fixes zero and exchanges left and right limits, so this does not give a
literal substitution on the three half-open word labels at their boundaries.

Induction is a variable-time restriction of a single rotation. The degree-five
torus map instead uses $\alpha+5\beta=2$ and preserves unit return time.
Neither calculation yields a planar similarity for disk boundaries or a
renormalization theorem for the full group action.

## Time measured in generators

**Proposition.** Count letters in the prescribed concatenation, without
cancellation or shortest-path minimization. For $(a,b,t)=(5,1,\alpha)$
or $(4,2,\beta)$ the roof and its sum are
$$
r(x)=a+b\lfloor x+t\rfloor,\qquad
L_N(x)=aN+b\lfloor x+Nt\rfloor.
$$
The first two words have length $a$, the last $a+b$, including equality
at the wrap. At step $i$ the carry is the difference of consecutive floors
of $x+it$, which telescopes. In particular
$$
L_N(x)-N(a+bt)=b(x-R_t^N x),\qquad |L_N(x)-N(a+bt)|<b.
$$
At a positive induction step the base returns after a single wrap, so its
letter cost is $ak+b$ for the first-row time $k$. Repeated induction concatenates
the original words in orbit order. The same formula for $L_N$ applies with
$N$ the total number of original steps.

The identity $r(x)-bx=a+bt-bR_t x$ identifies the time coordinate $s-bx$
with the constant-roof clock under the suspension gluing
$(x,r(x))\sim(R_t x,0)$. This uses a half-open chart. The transfer function
has a jump of size $b$ at the seam, and the roof jumps at the wrap. No
continuous real transfer on the unsplit circle could give that discontinuous
difference. The calculation gives a measurable change of coordinates, with
no continuity claim across an unsplit seam.

The order-five mean exceeds the order-ten mean by $1+\alpha-2\beta>1$.
Consequently at equal step counts the order-five length exceeds the
order-ten length by more than $N-3$, for **all** starting phases. In
particular the unit-time cover cannot synchronize these prescribed paths
in raw letters even up to bounded shifts. This argument leaves open other
codings or a rescaled clock.

## Scope and references

In `TDCSG.Suspension`, `Induction` proves the table and nesting
(`Digit.forward`, `Digit.backward`, `Induces.trans`). `InductionGolden`
proves the continued-fraction digits, threefold returns, both switch identities
and `clock_gap`. `Clock`, `ClockWords` and `ClockPath` give the phase, discrepancy
and floor identities and identify the lengths of the actual paths. The
interpretations about reflection, measurable gluing and continuity are written
arguments. For context see [Viana on interval exchanges](https://w3.impa.br/~viana/out/ietf.pdf)
and [Lothaire, *Algebraic Combinatorics on Words*, chapter 2](https://ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf#page=50)
on mechanical words. The binary carries form the lower mechanical word.
The full three-way word selection retains the additional mark.
