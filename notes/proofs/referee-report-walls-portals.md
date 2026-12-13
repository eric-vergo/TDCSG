# Referee report on the critical grid and Penrose obstructions

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Conclusion.** For the interior order-five action the exact condition
is $r>R=\sqrt{3+\varphi}$. This holds for either one-sided Penrose graph
and for the square quadrant, for injections and for maps of any fixed
positive maximum multiplicity. The bound on the actual word length is
common to all edges. Neither the orbit nor the words are prescribed.
At equality some orbits are infinite but even a local edge bound forces
excess multiplicity in every sufficiently large ball of Penrose vertices.
[Article](../walls.md#21-bounded-turns-on-arbitrary-vertex-assignments) ·
[Four equivalences](../../TDCSG/Walls/PortalPenrose.lean)

## Proof checks

1. **Lens and cuts.** Write $L_0=\varphi-1/2$ and $\kappa=(2\varphi+1)/4$.
   At weight zero,
   $\operatorname{Re}P(a)=(1+\varphi/2)a_0+L_0(a_1+a_4)$ and
   $(1+\varphi/2)/L_0=\varphi$. Recurrence near a half-period is
   uniform in the phase, hence in the centre and requested level.
   At the horizontally more distant end of the crossing, reflect if
   necessary so the displacement $v$ satisfies
   $\operatorname{Re}v>\kappa-\eta$, $\eta=\min(1/8,\varepsilon^2/2)$.
   A second neighbour requires $|v-\zeta^j|\le R/2$ for $j\ne0$.
   Directions $2,3$ give a real part above
   $\kappa-1/8+\varphi/2>3/2>R/2$. For $j=1,4$, let $t=(2-\varphi)/2$.
   Then $v_*=1+t\zeta^j$ has real part $\kappa$ and
   $|v_*|^2=|v_*-\zeta^j|^2=R^2/4$. The weighted average with weights
   $1-t,t$ of the two squared distances changes from its value there
   by $2\operatorname{Re}(v-v_*)+|v-v_*|^2$. Thus
   $|v-v_*|<\varepsilon$. Undoing the reflection gives the four offsets
   $-v_*,v_*-1$.
   [Lens](../../TDCSG/Walls/PortalLens.lean) ·
   [Portals](../../TDCSG/Walls/Portal.lean) ·
   [Recurrence](../../TDCSG/Walls/PortalLevel.lean)
2. **Walks and words.** Both starting labels $0,e_0$ and their neighbours
   satisfy $l<a_0\le h$ for $l\le-2$, $h\ge2$. On a simple path from
   either start the inside end of a first crossing already has another
   neighbour. Away from portals the outside end must be a leaf. This
   explains the extra layer $l\le a_0\le h+1$. For seed $z$, put $2x=z+1$.
   Each prefix output $y$ satisfies $2x-2P(a)=\zeta^j(y+1)$. The right
   label is $a+e_j$. A right turn updates $a$ by $e_j-e_{j'}$, a left
   turn preserves $a$ and an idle letter preserves both labels. Each
   coordinate of $a$ thus has absolute value at most the prefix length.
   Only the weight-zero label can be a portal. When both centres are
   available the edge between them survives if the left frame avoids
   the forbidden set. This tracks reachability for each available centre
   even when the other one leaves the window. The extra unit in coordinate
   one covers the right label. A seed outside both disks stays fixed and
   is counted separately.
   [Walks](../../TDCSG/Walls/PortalWalk.lean) ·
   [Frames](../../TDCSG/Walls/PortalFrame.lean)
3. **Counting.** For differences $d$ of weight zero with $d_0=0$,
   $|d_1|\le H$ and $|P(d)|\le3$, projection along directions $0,1$
   bounds $|d_1+d_4|,|d_2|$ by $3+2H$. The weight then bounds $d_3$.
   Call this finite difference set $D_H$. For the strip there are two
   centres, five orientations, two weights, $h-l+2$ first coordinates
   and $2M+3\le2(M+2)$ second coordinates. At fixed weight and coordinate
   pair subtract one representative. Every difference is in $D_0$ since
   the window diameter is $R<3$. For the forbidden set take
   $2\varepsilon\le3$ no larger than the least nonzero projection norm
   in $D_H$. A cut, tip, sign and quotient $\lfloor|a_1|/H\rfloor$
   determine at most one label. A pair would have difference in $D_H$
   with projection norm strictly below $2\varepsilon$, and the fixed-weight
   projection is injective. Two cuts, four tips, two signs and five
   orientations give the factor $80$. Coincidences only decrease the counts.
   [Counts](../../TDCSG/Walls/PortalCount.lean)
4. **Order of choices.** Take $b=B+1$, let $W$ count the permutations
   of words of length at most $b$ at $R$, and put $C=40|D_0|$.
   Fix $L=3+J(1+C(2b+8)(3b+2))$, then $H=1+80JW(3bL+1)$.
   Choose the tolerance and its recurrence bound $K$ before setting
   $n=H(K+1)$, $N=Ln$, $M=3bN$. Thus $K<n$. Levels within $K$ of
   $\pm(b+2)n$ have distance at least $bn$ from zero and strip width
   at most $(2b+8)n$. Forbidden points cost at most
   $80JW(3bL+1)(K+1)<n$ after multiplication by $JW$. The strip and
   seed cost at most $J(1+C(2b+8)(3b+2))nN<(L-1)nN=N(N-n)$.
   Only the locations of the levels need depend on the seed.
   [Budgets](../../TDCSG/Walls/PortalBudgets.lean)
5. **Finite square.** Deleting letters inactive on a given trajectory
   preserves all retained turns at larger radii, so we may work at $R$.
   Under each short permutation every forbidden point has one preimage,
   costing at most $J$ grid vertices. Fewer than $n$ marked vertices
   leave an intact column among the first $n$ and at least $N-n$ intact
   rows. The first leg to the column need not avoid forbidden points.
   It takes at most $bn$ letters and its endpoint is safe even for the
   empty word. Along the column and across an intact row every intermediate
   prefix is safe, including for a step using an inverse word. The three
   legs fit the $3bN$ bound. The strip and seed cannot hold all those
   rows. No consistency of edge words around a square is needed.
   [Definitions](../../TDCSG/Walls/PortalGrid.lean) ·
   [Routes](../../TDCSG/Walls/PortalGridPath.lean) ·
   [Contradiction](../../TDCSG/Walls/PortalGridObstruction.lean)
6. **Every Penrose ball.** The covering radius $\tau=\varphi-1<1$
   permits distinct samples at sites of spacing two. Consecutive samples
   are at distance at most $2+2\tau<4$. The graph distance squared is at
   most $113$, hence ten edges suffice. Take the square obstruction with
   $10B,J$. Each connecting walk stays in the closed ball of radius
   $4N+11$ about the sampling centre $c$. Finiteness follows by matching
   the patch in the origin ball of radius $4N+11+|c|$ to a generic
   pentagrid. The global Penrose fiber condition includes finiteness and
   grid fibers lie in a finite product. Natural-number cardinality never
   miscounts an infinite fiber as zero.
   [Sampling](../../TDCSG/Walls/PortalPenroseGrid.lean) ·
   [Patches](../../TDCSG/Walls/PortalPenrosePatch.lean)

## Independent examples and arithmetic

For $x=1+t\zeta$, take the crossing $0\to e_0$. The signed midpoint is
exactly $-L_0/2$. For $0,e_0,e_1,e_0-e_2$ the values of $4|P(a)-x|^2$
are respectively $3+\varphi,5-3\varphi,3+\varphi,3+\varphi$. Both ends
have another neighbour in the closed window. The first label is a portal
at every positive tolerance. This checks the boundary convention and
shows why non-leaf crossings must be allowed at a selected level.

I enumerated all 21,845 words of length zero through seven for each of
three seeds. I represented points by five integer coefficients, subtracting
the last coefficient from all five. Rotations use cyclic shifts about
the chosen centre. At every prefix I checked both frame equations, the
two window tests and the coordinate bound against direct disk trajectories.
Extensions count each letter from each word of length below seven.

| Seed | Active extensions | Of these, exact boundary | Idle extensions | Distinct endpoints |
| --- | ---: | ---: | ---: | ---: |
| $2x-1=\zeta-\zeta^2$ | 14,846 | 7,400 | 6,998 | 99 |
| $0$ | 14,732 | 0 | 7,112 | 111 |
| $20$ | 0 | 0 | 21,844 | 1 |

For exact comparisons put $s_i=\sum_j a_j a_{j+i}$ with cyclic indices.
Then $|P(a)|^2=(s_0-s_1)+(s_1-s_2)\varphi$. The sign of $u+v\varphi$
is the sign of $2u+v+v\sqrt5$, decided by squaring when the two terms
have opposite signs. To enumerate $D_H$, use $|d_1+d_4|\le3/L_0<3$
and $|d_2|\le3+2H$. Loop over $d_1\in[-H,H]$, $d_1+d_4\in[-2,2]$
and the indicated range of $d_2$. Set $d_0=0$, recover $d_3$ by zero
weight and keep squared norms at most nine.

| $H$ | Cardinality of $D_H$ | Minimum nonzero squared projection norm |
| ---: | ---: | ---: |
| 0 | 23 | $3-\varphi$ |
| 1 | 65 | $18-11\varphi$ |
| 32 | 1,391 | $5778-3571\varphi$ |

In particular $C=920$ works in the strip estimate. These computations
do not determine the smallest obstructed square. The two-by-two example
in the article uses four distinct powers of $\zeta$ around the left centre
with costs one and two. Even for budget zero a constant assignment meets
all edge conditions, so the finite obstructions have nonempty hypotheses.

Above $R$ the uniform words give the injections. For the grid lower
distance estimate in the article, use the samples chosen within $\tau$
of the sites. The exported sampling statement only records radial control
from the centre and short walks. Pointwise control follows by making the
choices from the covering theorem. The two distance comparisons in
Section 21 are deductions for the displayed maps. They impose no lower
distance requirement on the arbitrary assignments in the equivalences.

## Formal verification

Both public imports in [TDCSG.Walls](../../TDCSG/Walls.lean) matter.
The grid obstruction uses the budgets privately, so the umbrella also
imports them directly. Lean 4.36.0 completed the public build in 9,368
jobs, with no warnings in the reviewed modules. Existing unused tactic
warnings numbered eight in `CriticalRadius/Eight.lean` and twelve in
`CriticalRadius/Twelve.lean`. The local `lake test` run passed 4,654
self-tests, checked 16 animations with zero engine errors, and found
no label gaps below three pixels.

| Defining modules | Theorems | Definitions |
| --- | ---: | ---: |
| `Portal`, `PortalLens`, `PortalLevel`, `PortalWalk`, `PortalFrame` | 7 | 7 |
| `PortalCount`, `PortalBudgets` | 3 | 0 |
| `PortalGrid`, `PortalGridPath`, `PortalGridObstruction` | 5 | 3 |
| `PortalPenroseGrid`, `PortalPenrosePatch`, `PortalPenrose` | 14 | 2 |
| Total | 29 | 12 |

Every public root, including the generated equation `portalTip.eq_1`,
matched both the `#print axioms` output and its own declaration kind in
the `leanexport` 3.1.0 stream. The stream had 26,107 distinct theorem
names, 8,061 definitions, 816 inductive types, 915 constructors and 818
recursors. Both checks found exactly `propext`, `Classical.choice` and
`Quot.sound`. `leanchecker --from-export` accepted the full dependency
closure in the empty default kernel environment.

Nineteen fresh examples with only `import TDCSG` checked the infinite
orbit at equality, both failed injections, failed bounded multiplicities
at equality and at zero, the depth-16 map and grid at $11/5$, constant
assignments, a positive obstruction size, a uniform lower patch count,
distinct nearby samples, recurrence and portal counts, transport of both
budgets to the grid, the Penrose lower distance comparison for distinct
vertices, and local collisions at arbitrary centres.

## Reproducing the replay

Use the [wall recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and the [root kinds and decoder](referee-report-walls-star.md#reproducing-the-replay).
Include definitions by removing the initial theorem-only filter. Select
the thirteen modules in the table with this predicate at this revision.

```lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Walls.Portal"
```

The inventory must have 41 roots with the counts above. The explicit
import of `PortalBudgets` can also be tested by checking
`TDCSG.Five.Label.exists_portal_budgets` after `import TDCSG`.
