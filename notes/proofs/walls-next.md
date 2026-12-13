# Questions after recovering the Penrose windows

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Bob Hearn’s talk motivates the question of which geometric patterns a disk
experiment selects. The four-stage construction gives a specified observation
rule for the exterior model. Matching a photographed overlay would require
its scale, orientation, center and observation rule. [Motivation](../physics.md)

## 1. What is the least observer period?

For a field observer $c$, take $D$ and $b$ with $P(b)=D(c+1)/2$ as in
the [period proof](walls-observer-period.md). On labels projecting to
$Dz$, study the orbit under $T$ modulo $D$ of the unordered pair
$\{-b,(D/5)\Omega-b\}$. Look for periods that swap the two residues.
At the midpoint observer $c=0$, try $D=10$ and $b=\Omega$. The
candidate period is six, combining a sign change modulo five with a
return modulo two. Compare the window inequalities on each residue,
including all exact ties and both parities, before using the residue
orbit to predict a least period.

## 2. How many observer histories can be distinguished at finite resolution?

For observers $|c|,|d|\le1$, can a fixed $R,\varepsilon>0$ distinguish
every pair $c\ne d$ by some finite stage? Ask for a point inside the
radius-$R$ ball in one stage-$k$ pattern whose distance to every point
in the other stage-$k$ pattern is at least $\varepsilon$. For the
largest family distinguishable using stages $k\le N$, test the conjecture
of growth $\Theta(\varphi^{2N})$.

Use uniform bounded hits and seek uniform separation of the normalized
sets. Since changing the observer translates the whole pattern by
$(c-d)/(2\tau^k)$, try the first stage where this translation crosses a
small resolution threshold. For the lower bound restrict observers to a
small fixed subdisk so this first crossing occurs after bounded hits are
available. For the upper bound, use packing of observer
locations. This count would measure the resolution of observation
histories. Word complexity and arithmetic-clock return times would
require their own definitions and estimates.

## 3. What happens at singular shifts and with matching rules?

The generic construction identifies the four-window model with the
pentagrid and the one-sided observations select patches of its rhombs.
At zero shift the closed windows admit extra vertices.
Classify the choices at multiple grid crossings and determine which
tile patches occur in limits of nonsingular displacements. For each
selection that gives a rhomb tiling, ask which edge markings realize
the usual Penrose matching rules.
[Penrose observations](../walls.md#9-penrose-patches-from-four-observations)

## 4. What radius guarantees exposure along simple walks?

Conjecture that the sharp universal radius is $2\tau\approx1.236$ for
simple walks in the two middle layers, with physical centers scaled
by $2$ and $\tau=\varphi-1$. For a weight-two center, try the outward
normals $-\zeta^i$ between consecutive possible incident directions.
At weight three, reverse the normals. A previous center can occlude a
contact only if its unscaled distance from the current center is at most $r$.
For $r<2\tau$ and a generic shift the internal distance is less than
$2\varphi$. Parseval then gives $\sum_j d_j^2<5$ for the label
difference $d$ of weight $0$ or $\pm1$. Classify these differences.
The candidate short displacements are unit edges and the short roots
within a layer.

A shorter classification may use $e=d+Td-w\mathbf1$ with $w$ the
weight of $d$ in $\{0,1\}$, so $e$ has weight $-2w$. The bounds
$|P(e)|<2$ and $|I(e)|\le2$ give $\sum_j e_j^2<4$ by Parseval.
For $d\ne0$ this sum must be two by parity. Thus $e=e_i-e_j$ at
$w=0$ or $e=-e_i-e_j$ at $w=1$. Use strict pentagon component
bounds to exclude adjacent indices at $w=0$ and nonadjacent indices
at $w=1$.

Five unit neighbors cover the center's contact circle at
$r=2\tau$ because every radial direction makes angle at most
$36^\circ$ with a neighbor. For a candidate sharpness example,
take a weight-two vertex $p$ with $I(p)+u$ close to zero. Starting
at $q_0$, visit $q_i=p+e_i$ in order using the links
$$
q_i\to p+e_i-e_j\to p+e_i-e_j+e_{i+1}
\to p-e_j+e_{i+1}\to q_{i+1},\qquad j=i+3\bmod5,\quad 0\le i<4.
$$
End with $q_4\to p$. Check that the 18 sites are distinct and
lie in the middle windows. The proposed intermediate internal
displacement norms are $2\sin(36^\circ)$ and $\tau^2$.
This would cover the last contact circle on the all-active branch.
Analyze other histories and cancellation in completed words separately.
[Prefix tests](walls-record.md)

## 5. What changes beyond the current switch model?

Find the exact observability cost at odd budgets, where the reference
center change in the upper bound no longer drops out by evenness.
Track whether an exposed jump survives to the final output when more
letters are appended, using the adjacent affine formulas. For mixed
orders and other fields, first compute the weight and residue data and
the dimensions of the internal projections, then seek the corresponding
length tests and observation windows.
