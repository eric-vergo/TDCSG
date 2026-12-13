# Two golden tori and their clocks

Eric Vergo and OpenAI GPT-6.3 Astra

The [selected chord returns](suspension-itinerary.md) admit a five-sheeted
factor in return time. In letter time this factor requires a change of
speed. On the disks even an arbitrary pair of target maps cannot extend
the prescribed section projection equivariantly.

## Unit return time

Write $C=\mathbb R/\mathbb Z$, $T=C^2$ and $\varphi=(1+\sqrt5)/2$.
For the fivefold and tenfold chords respectively the increments are

$$
\alpha=1/\varphi,\qquad \beta=1/(\varphi+2),\qquad \alpha+5\beta=2.
$$

Both are irrational and lie in $(0,1)$. On $T$ use the continuous flow
$F_\tau^t(x,y)=(x+\tau t,y+t)$. The vertical coordinate gives first
return to $y=0$ at $t=1$, with return map $x\mapsto x+\tau$.
For irrational $\tau$ every two-sided orbit is dense. Indeed, choose a
time reaching the desired height, then vary it by integers to obtain a
dense subset of that horizontal circle.

The map $P(x,y)=(-5x+2y,y)$ satisfies $P F_\beta^t=F_\alpha^t P$.
It is a surjective covering. Multiplication by five on the first circle
is locally a homeomorphism, as is its product with the identity.
Postcompose with the involution $(u,y)\mapsto(2y-u,y)$ and use
compactness of the source. Its fibers are precisely the five translates
by $(j/5,0)$ for $0\le j<5$. These translations commute with the flow
and exhaust the deck transformations. In fact any continuous $g$ with
$P g=P$ agrees at zero with one translation, hence everywhere by
uniqueness of lifts.

The three marks $m_i(\tau)=(i(1-\tau)/2,0)$ for $i=0,1,2$ are distinct.
Since $-5(1-\beta)/2=(1-\alpha)/2-2$, each maps to the corresponding
mark. Of the five lifts of each target mark exactly one is marked.

See [Torus](../../TDCSG/Suspension/Torus.lean) and
[TorusCover](../../TDCSG/Suspension/TorusCover.lean), in particular
`isCoveringMap_cover`, `card_fiber`, `deck_classification`,
`deck_mark_mem_iff` and `denseRange_flow`.

## Letter time

Let $a>0$, $b,\tau\ge0$, $L=a+b\tau$. Set
$G^t=F_\tau^{t/L}$ and $S(x)=G^{-bx}(x,0)$ for $0\le x<1$.
The section is injective and meets every orbit. To see existence, flow
to height zero, take the horizontal representative $x$, then shift by
$-bx$ in letter time. No continuity across the cut is assumed.

**Return theorem.** For $x,y\in[0,1)$, $G^t S(x)=S(y)$ exactly when some
$n\in\mathbb Z$ satisfies

$$
y=\{x+n\tau\},\qquad t=na+b\lfloor x+n\tau\rfloor .
$$

Indeed the vertical coordinate says $(t-bx+by)/L=n$. The horizontal
coordinate then determines $y$, and substitution gives the time.
The sign of $t$ equals the sign of $n$, since the floor is nonnegative
for $n\ge0$ and nonpositive for $n\le0$. This proves injectivity at
zero. The times increase strictly with $n$, so the first positive one is
$a+b\lfloor x+\tau\rfloor$. At $n\ge0$ the formula agrees with the
[sum of letter counts](suspension-induction.md). In particular
$(a,b,\tau)=(5,1,\alpha)$ and $(4,2,\beta)$ give exactly the lengths
of the actual selected words, including at the cut.

In [LetterFlow](../../TDCSG/Suspension/LetterFlow.lean) see
`letterFlow_hit_iff`, `letterSection_injOn`, `letterSection_global`,
`letterFlow_clock`, `five_letter_return` and `ten_letter_return`.

Put $L_5=5+\alpha$, $L_{10}=4+2\beta$, $r=L_5/L_{10}$ and
$u=\{-5x\}$. Then

$$
P G_{10}^t=G_5^{rt}P,\qquad P S_{10}(x)=G_5^{u-2rx} S_5(u).
$$

No integral matrix on the unit tori intertwines the two letter flows
at unchanged time. Its bottom row $(c,d)$ would require
$c\beta+d=L_{10}/L_5$ even along the zero orbit. Equality modulo one
for every real time forces equality of speeds, since any nonzero
difference can accumulate half a turn. Yet
$19 L_{10}=(6+34\beta)L_5$, forcing $19c=34$ by irrationality.
This argument addresses integral linear maps.
See [LetterFlowCover](../../TDCSG/Suspension/LetterFlowCover.lean),
especially `cover_letterSection` and `no_letter_row`.

## The fiber over zero on the disks

At the tenfold critical radius write $z(x)$ for the physical point of
phase $x$. The lifts $0,1/5,4/5$ all project to zero. The first two
choose the same word. Its required radius equals the critical radius at
zero and is strictly smaller at $1/5$. The last lift is also strict but
chooses six letters instead of four. The global affine words at $1/5$
and $4/5$ differ everywhere because their displacements differ by a
whole chord. Their derivatives still equal one, consistent with
preservation of all Taylor coefficients after recentering. These are
claims about the chosen words and their costs, without minimization
over other words.

For the full actions, the left generator fixes $z(0)$ and the right
generator fixes $z(4/5)$ because the respective points lie outside
the corresponding disks. Suppose $H$ intertwines these generators
with any two functions and identifies those points. Both target
functions fix their common image, so its fiber is forward invariant.
The generators have finite order, hence the fiber contains the full
orbit of $z(0)$, in particular $z(\beta)$ by the actual return word.
But the section projection takes $0$ to $0$ and $\beta$ to $\alpha$,
distinct points on the fivefold chord. Thus no such $H$ agrees with
the section prescription. This leaves open maps with different
prescriptions.

See [Obstruction](../../TDCSG/Suspension/Obstruction.lean),
`collapse_of_semiconj` and `no_full_action_extension`, and
[ObstructionData](../../TDCSG/Suspension/ObstructionData.lean),
`globalWord_fifths_ne` and the `not_descends` results.
