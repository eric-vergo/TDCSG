# Which exterior turns create a new cut?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Every unbounded walk along the ten oriented Penrose rhomb directions can be
programmed to produce infinitely many distinct visible circles.** At each
exposed contact, the physical word ending at that turn jumps across an arc.
There is no promise of a new visible arc at every edge. A path vertex and the
intermediate centre on the way to it can both lie behind earlier obstacles.
See the [two covered tests](../../TDCSG/Physics/HiddenExterior.lean) at
$r\ge\sqrt{3+\varphi}$ for a concrete example on the all-active branch.

## The wall seen from the source

Fix centres $-1,1$, order $n\ge 2$, radius $r>0$, and $\zeta=e^{2\pi i/n}$.
A forward letter about $a$ acts by $a+\zeta^{-1}(x-a)$ when $|x-a|>r$.
The whole closed disk, including its circle, stays fixed. An inverse letter
uses $\zeta$ on the same strict exterior. Words run from left to right.

For each decomposition $w=u\ell v$, let $F_u$ be the unrestricted motion of
$u$. Place the obstacle for $\ell$ at $c=F_u^{-1}(a_\ell)$, even if some
of the preceding tests could fail. Write $C(w)$ for the set of these centres.
[Exterior](../../TDCSG/Physics/Exterior.lean) proves in `active_iff` that the
initial points where **every** turn selects the exterior are exactly

$$
 A(w)=\mathbb C\setminus\bigcup_{c\in C(w)}\overline B(c,r).
$$

Indeed the distance to the next centre in the moving frame is $|x-c|$.
On $A(w)$ the physical word equals $F_w$. This set is open and contains
all points of sufficiently large norm for every finite $w$. The bound may
depend on $w$. There is no assertion of one starting point passing the
tests of an entire infinite walk.

Every frontier point passes all the weak tests $|x-c|\ge r$ and has at
least one equality (`frontier_contact`). These are necessary conditions.
For an individual new test, the exact exposure criterion on the open
preceding branch is

$$
 A(u)\cap\{x:|x-c|=r\}\ne\varnothing.
$$

At any such $x$, the earlier tests stay strict on a neighbourhood.
Points on both open sides approach $x$, and the newly active side follows
$F_{u\ell}$. The value at $x$ is $F_u(x)$, a distance
$r|1-\zeta|>0$ from the active limit. Thus there is a whole arc of
discontinuities of the physical word $u\ell$. See `contact_sides`,
`discontinuous_snoc` and `exposed_arc` in
[ExteriorCuts](../../TDCSG/Physics/ExteriorCuts.lean).
Appending the inverse letter can undo the jump. Conversely a test hidden
on this branch can still matter for points where some earlier turn was idle.

## Programming an edge

Suppose $F_w^{-1}$ has linear part $\zeta^e$. After $k$ forward turns at
$a$, the next pulled centre at $b$ differs from the current one by
$\zeta^{e+k}(b-a)$. The choices $1\le k\le n$ give every exponent modulo
$n$, including a full turn when required. Repeating one centre repeats its
test. Starting at the left, two runs therefore give

$$
 p\ \longrightarrow\ p+2\zeta^i\ \longrightarrow\
 p+2(\zeta^i-\zeta^j).
$$

The left and right runs test exactly the first two displayed centres, in
addition to the previous obstacles. The endpoint is tested by the next
left letter. [ExteriorProgram](../../TDCSG/Physics/ExteriorProgram.lean)
proves this exact set equality in `macrostep`. The theorem `program`
chooses one coherent family $W_0=[], W_{k+1}=W_k a^{u_k} b^{v_k}$.
The next left test after $W_k$ is at the prescribed vertex $p_k$.

For order five, translate the first vertex to $-1$ and place the first
oriented ray along $1-\zeta$, with side length $2|1-\zeta|$. The ten
directions are obtained by powers of $e^{\pi i/5}=-\zeta^3$. Each vector
$2(1-\zeta)(-\zeta^3)^d$ is a difference of the indicated form, since a
minus sign simply swaps the exponents. The theorem `five_cuts` in
[ExteriorFive](../../TDCSG/Physics/ExteriorFive.lean) applies to any
unbounded path with these steps. In particular it applies to edge walks
in a Penrose rhomb tiling in these coordinates. The Lean hypothesis is
the direction and length condition. It does not require an encoding of
tiling matching rules.

## Why infinitely many cuts survive

If $|c|$ strictly exceeds the norms of all previous centres and $c\ne 0$,
take $x=c+r c/|c|$. For every earlier $d$,

$$
 |x-d|\ge |c|+r-|d|>r.
$$

This proves exposure (`record_contact`). Given any positive threshold,
take the first test beyond it in a finite word that reaches that far.
It is a strict record, so the exposed centres themselves are unbounded
(`infinite_cuts`). For a programmed unbounded path, the next left tests
alone reach arbitrarily far. A right test can cross the threshold first.
The argument includes both layers and counts distinct circles even when
the path revisits vertices.

## A quotient at infinity

[ExteriorInfinity](../../TDCSG/Physics/ExteriorInfinity.lean) proves
`run_inverse`, `agree_at_infinity_iff` and `infinite_actions`. Two exterior
words agree outside a bounded set exactly when their unrestricted motions
are equal. For the forward implication evaluate the unrestricted affine
actions at $x+t$ and $x-t$ for sufficiently large $|t|$, then average.
The reverse implication uses the simultaneous exterior of the two finite
obstacle sets.

Consequently the rule sending a physical word action to its unrestricted
motion is a well-defined surjective homomorphism onto the group generated
by the unrestricted turns. Its kernel consists precisely of actions
supported in a bounded set. This group description follows from the word
identities and composition. Lean states the equality criterion directly.
The word $a^{-1}b$ acts at infinity by translation through
$2(1-\zeta^{-1})\ne 0$. Its powers distinguish infinitely many physical
actions for every finite radius.
