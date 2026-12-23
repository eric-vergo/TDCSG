# Three parallel moves that require selective idling

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [fivefold annulus](walls-target-tree.md), **every pair** of three
translation requests can share a word of at most 51 active turns. **No word
of any length** works with every turn active on all three starts. Yet one
62-letter word realizes all three requests under the actual disk action.
All three conclusions hold throughout
$R=\sqrt{14753-9114\varphi}\le r<5/2$, where $\varphi=(1+\sqrt5)/2$.
[Lean proof](../../TDCSG/Walls/ActiveTrap.lean) ·
[Replay lemmas](../../TDCSG/Walls/ActiveTrapReplay.lean)

## The requests

Use the closed order-five disks centred at $\pm1$. Write $\zeta=e^{2\pi i/5}$.
The address $(a,b,c,d)$ denotes
$q=a+b\zeta+c\zeta^2+d\zeta^3$. Its physical point is
$X(q)=(1-\zeta)(13-8\varphi)q$. Take $p_i=q_i+2$ and request
$X(p_i)\mapsto X(q_i)$.

| $i$ | Destination $q_i$ | Active witness length with $i$ omitted | Idle turns at $p_i$ in the common word |
|---:|---|---:|---|
| 0 | $(3,6,0,-6)$ | 45 | 3, 10, 38, 40 |
| 1 | $(3,10,8,2)$ | 48 | 5, 6, 8, 10, 34, 41 |
| 2 | $(7,14,4,-2)$ | 51 | 7, 9, 36, 37, 39, 41 |

In `TDCSG.Walls.ActiveTrap`, `mem_annulusTargets` and `sites_nodup`
place six distinct points on the 312-site list. The words in `pairWord_spec`
all give the same unrestricted translation $z\mapsto z-X(2)$ by
`site_source` and `pairWord_global`. Thus even among spellings of one
fixed translation, the three sets of words active at the respective
sources intersect in pairs and have empty triple intersection.

## Why longer words cannot help

The cost `wordCost` is the largest pre-turn distance to the chosen centre
along the unrestricted rotations. Track the three points together.
For each of 21 listed configurations, check all four signed turns.
Whenever the unrestricted turn leaves the list, at least one point
starts at distance $\ge5/2$ from the chosen centre. The proof checks this bound
by integer comparisons in $\mathbb Z[\varphi]$. Induction confines every word
whose three costs are below $5/2$ to the list. Even the first destination
is absent from its first coordinates. This proves `cost_gap` and
`not_jointly_active`. Exact replays reach all 21 configurations at $R$,
and their first coordinates are pairwise distinct. The physical count
is `component_ncard`.

The [executable](../../scripts/walls/ActiveTrap.lean) checks the graph as one
right pentagon with a left pentagon at each vertex except the one reached
by two clockwise right turns. It also checks the one-based idle positions
above. Lowercase `a,b` turn the left and right disks clockwise, uppercase
letters reverse them, and words run left to right.

```text
BabAbbABaBaaBABabaBABAbabABAbabAbaBaaBAbABBabaBABababABAbabABA
```

For this word `commonWord_spec` certifies every active step at $R$ and
every idle step by a distance of at least $5/2$. The script theorem
`selective_idle` proves that every solution has a turn changing one point
while another lies strictly outside its disk. Otherwise one could delete
every turn that fails any test and keep all three endpoints.

## Scope and checks

[Hearn et al., pp. 30–31](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2)
describe how different regions undergo different turns. The all-active
test resembles the requirement in [Vorel, §2.3](https://arxiv.org/pdf/1403.3972#page=4)
that a word be defined throughout a chosen subset. Here the endpoints
are prescribed separately, and the signed turns preserve distinctness.

On [another triple](walls-target-edges.md), `TargetEdges.piecewise_physical`
and `TargetEdges.active_physical` certify 52 and 183 turns respectively.
For the present triple 62 is an upper bound. The optimal length and the
first radius admitting a common active spelling remain open. A next test
is whether finer annuli admit arbitrarily large finite ratios of active
to piecewise length.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build +TDCSG.Walls.ActiveTrap
lake env lean --run scripts/walls/ActiveTrap.lean --check
lake env lean scripts/walls/TargetEdges.lean
```
