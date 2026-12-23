# Algebraicity from directed interval returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A finite interval cover can force infinite orbits even if its actual
words admit a periodic itinerary. The choice of successor matters.
This gives a sufficient condition for algebraicity at onset in the
problem posed by [Hearn et al., p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8).
For comparison, [Drach, Staresinic and van Strien](https://arxiv.org/abs/2605.00186)
study translations on a finite partition with possibly overlapping images.
Here even the source intervals may overlap, and we select among closed
branches. No genericity theorem is used.

## The directed criterion

Keep the [interval certificate](interval-trap.md) on the segment
$c+xv$, $0\le x\le L$, with closed cells $I_i=[a_i,b_i]$. Each cell
has one signed mixed word, active at both endpoints, translating by
$d_i v$ into the carrier. Choose a directed graph $E$ on the cells with
$$
 I_i+d_i\subseteq\bigcup_{iEj} I_j.
$$
At a tie one chosen successor suffices. Assume every nonempty closed
directed walk has nonzero total displacement, counting each edge $iEj$
with weight $d_i$. This is `Acyclic` on pairs $(i,x)$, allowing arbitrary
$x\in\mathbb R$ when testing the graph.

**Theorem.** For nonzero orders, every point of the segment has infinite
orbit. For admissible orders $(m,n)$, a certificate of this kind at the
common first radius $F(m,n)$ implies that $F(m,n)$ is algebraic over
$\mathbb Q$.
[Lean](../../TDCSG/CriticalRadius/DirectedTrap.lean) ·
`Certificate.infinite_orbit_of_routes` · `Certificate.isAlgebraic_firstRadius_of_routes`

Choose successors and replay the words. Convexity gives activity on the
entire cell. A repeated pair of cell and coordinate would give a forbidden
walk. Since there are finitely many cells and $v\ne0$, the orbit is infinite.
In particular some step is nonzero. A useful sufficient test takes any
additive $P:\mathbb R\to\mathbb R$ and vertex values $u_i$ with
$u_i<P(d_i)+u_j$ on every edge. Then $P(x)+u_i$ strictly increases.
See `acyclic_of_potential` and `Escapes.acyclic`.

For descent at a hypothetical transcendental onset, choose a nonzero
step $q$ and move coordinates by $f_t(x)=x-tqD(x/q)$ as in the interval
proof. Every $d_i v$ lies in the common rotation field by expansion of
the active word, so $f_t(x+d_i)=f_t(x)+d_i$. For each source include
both translated endpoints with all the cuts. Their finitely many weak
comparisons persist for small positive $t$. To cover a moved image point
equal to a moved endpoint in that image, use its original covering cell.
Otherwise take the last original cut whose image is below the point
and the first whose image is above it, counting the two translated
endpoints as cuts. A successor covering a point strictly between those
cuts covers the moved point after adjustment. This proves
`Certificate.eventually_routes`. The unchanged graph then gives an infinite
orbit at the smaller radius, a contradiction.

At seven, transcendence would force a zero-displacement closed walk
in **every** covering graph (`Certificate.directed_cancellation_seven`).
Such a walk need not be executable at a common starting coordinate.

## Four levels and a seam

For irrational $0<\alpha<1$, use the following
[tower](../../TDCSG/CriticalRadius/DirectedTrapTower.lean).

| Cell | Coordinates | Step | Successors | Potential |
|---|---|---|---|---|
| A | $[0,1]$ | $1$ | B | $0$ |
| B | $[1,2]$ | $2$ | D | $1/4$ |
| D | $[3,4]$ | $-1$ | C₀, C₁ | $1/2$ |
| C₀ | $[2,3-\alpha]$ | $\alpha-2$ | A | $3/4$ |
| C₁ | $[3-\alpha,3]$ | $\alpha-3$ | A | $3/4$ |

Take a rational linear functional vanishing on $1$ and sending $\alpha$
to $1$. It exists by duality on the quotient by the rational span of
$1$. The table passes the potential test. Every cell has a point in its
interior belonging to no other cell. The opposite steps of A and D
defeat the old formal test. More strongly, the unrestricted words
D, D, B are active from coordinate four and give the identity through
$4\to3\to2\to4$. The selected successors still give an infinite orbit
from four. See `Tower.indispensable`, `Tower.acyclic` and `Tower.seam_cycle`.

The improvement concerns a given cover. Grouping four moves from A
yields the two steps $\alpha,\alpha-1$ on $[0,1]$ at the very same radius
(`Tower.reblock`). Thus this example supplies no new upper bound.
Conversely, opposite unit translations on two adjacent unit intervals
force alternation on their interiors, so no graph can certify that
example (`forced_cycle`).

## Where the words exist

Write $N=\operatorname{lcm}(m,n)$ and $K=\mathbb Q(e^{2\pi i/N})$.
Every placement forces $\alpha\in K$ by dividing the C₀ displacement
by the A displacement and adding two (`Tower.Placed.slope`).

* For admissible $(m,n)$ with $\varphi(N)=4$, irrational
  $\alpha\in K\cap(0,1)$ and any $\varepsilon>0$, the infimum of tower
  radii with $0<\|v\|<\varepsilon$ is exactly $F(m,n)$ (`Tower.mixed`).
  This includes the golden slope at $(5,10)$. Attainment is open here.
* At $(7,7)$ every such field slope works at base zero and arbitrarily
  small scale for every $s>B=1.623576155884372$ (`Tower.seven`).
  The [checks](../../scripts/critical-radius/DirectedTrap.lean) take the fractional part
  of $2\cos(2\pi/7)$ at $s=1.623576155884373$ with $\|v\|<10^{-12}$.
  The golden slope fails at all radii. Neither tower placement at $B$
  nor algebraicity at sevenfold onset follows.

For the construction, the [short-shift argument](critical-quartic-tracks.md)
supplies words for $\alpha$ and $\alpha-1$ at scale $\|v\|<\delta$.
At a seed $p$ the hypothesis is that the rational span of shifts of norm
at most $\delta$ at radius $r$ contains $h,\alpha h,\alpha^2 h$ for some
$h\ne0$. The words cost at most $r+(\varphi(N)+2)\delta$ at $p$.
Replaying on four levels based at $c$ costs at most another
$4\delta+|c-p|$. Compose the first word with the reverse of the second
to add one. Doubling and reversing supply the remaining integer moves.
For either C branch first add $\alpha-1$, then subtract one or two.
All intermediate coordinates between these words stay on the carrier
(`Tower.of_triple`).

The quartic rank test supplies the triple at any infinite seed at onset.
At seven, choose $\delta\le (s-B)/14$ and consecutive
[rotation centres](critical-rotation-centres.md) $p=C^k,q=C^{k+1}$
with $|p|<\delta/4$. Their distance is below $\delta/2$. The cubic line
from this pair supplies the triple at $r=B+\delta$, leaving room to
recenter at zero. A next test is a directed system with overlapping
images and no common floor of bounded return time. Check whether
refining the cells by one more legal transition eliminates spurious
zero walks there.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.CriticalRadius.DirectedTrapTower
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/critical-radius/DirectedTrap.lean
```
