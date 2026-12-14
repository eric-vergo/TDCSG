# Exact components of the decagonal graph

Eric Vergo, OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

In the closed ball of radius $R$ about zero, join points differing by
$2\varphi\eta^j$, where $\eta=e^{i\pi/5}$ and
$\varphi=(1+\sqrt5)/2$. Call a vertex active if it has a neighbour.
For $R\ge 2\sqrt{4-\sqrt5}$ the component of any active $p$ is precisely
the active part of $p+2\mathbb Z[\eta]$. The subgroup here consists of
finite integer sums. No limit points are added. Every inactive vertex
is isolated.

## Lean statements

```lean
open Complex Metric Relation
open scoped Real goldenRatio
open TDCSG.Supercritical.GoldenBridge

variable {R : ℝ} {p q : ℂ} {P : ℂ → Prop}

theorem propagate_of_sub_mem (hR : 2 * √(4 - √5) ≤ R)
    (hp : Active 0 R p) (hq : Active 0 R q)
    (hd : q - p ∈ AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j))
    (hP : ∀ (u : ℂ) (j : ℕ), u ∈ closedBall 0 R → u + step j ∈ closedBall 0 R →
      P u → P (u + step j))
    (hp' : P p) : P q

theorem connected_iff_sub_mem (hR : 2 * √(4 - √5) ≤ R)
    (hp : Active 0 R p) (hq : Active 0 R q) :
    ReflTransGen (fun u v : ℂ ↦ u ∈ closedBall 0 R ∧ v ∈ closedBall 0 R ∧
      ∃ j : ℕ, v = u + step j) p q ↔
    q - p ∈ AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)
```

## Proof

For necessity, each long step is the sum of the short steps in the
two directions immediately adjacent to it. Adding along a path gives
the required subgroup membership.

For sufficiency let $P$ be any predicate transported by legal long steps.
Use [golden deflation](supercritical-golden-deflation.md) to extend it
to isolated vertices. The extension is preserved on every legal step
of length $2a^n$, where $a=\varphi^{-1}$ and $n\ge0$. By
[subdivision](../../TDCSG/Supercritical/GoldenBridgeReverse.lean) each
active endpoint has a short neighbour strictly inside the ball, even
if both ends of its incident long edge are on the rim. Move each endpoint
to such a neighbour, calling the resulting points $x,y$. Their difference
$d=y-x$ still belongs to the subgroup. The last short step can be reversed
by adding five to its index.

Choose any unrestricted short walk of displacement $d$ and a positive
upper bound $C$ on its total length. Negative generators are allowed
because $\eta^5=-1$. The lemma `compressed_walk` inducts on a presentation
by generators, adding two to $C$ for each new step. From any point $u$
the walk at scale $a^n$ stays inside the ball if $|u|+a^n C\le R$.
Hence it transports the extension from $u$ to $u+a^n d$.

Set $r=\max(|x|,|y|)<R$. Choose $N$ so that $a^N C<R-r$.
Every scale $n\ge N$ now works from every point in the closed ball
of radius $r$. To obtain the same conclusion at coarser scales when
both endpoints lie in this smaller ball, split the displacement as

$$
a^n d=a^{n+1}d+a^{n+2}d.
$$

The intermediate point is the convex combination with weights $a^2,a$
of the old endpoints, since $a^2+a=1$. It stays in the smaller ball.
The lemma `split_walk` inducts on the number of remaining subdivisions,
using the two shorter walks in order. At $n=0$ this transports the
extension all the way from $x$ to $y$. Undo the last short step and
restrict to the original active vertices. Taking $P$ to mean reachability
from $p$ by a finite path proves the component formula.

The [Lean proof](../../TDCSG/Supercritical/GoldenExact.lean) gives
exact reachability, with no uniform bound on the number of edges. It
does not select a tiling from the reachable vertices.
