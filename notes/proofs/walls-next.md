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

## 4. Which jumps persist through other activation histories?

The universal all-active terminal-contact threshold for simple
middle-level walks is $2/\varphi$ with centers scaled by two.
One 17-switch word has discontinuity arcs on all 18 ring circles
below the threshold. At or above it the ordered ring tests block
the all-active terminal contact. Use the branch criterion to
classify which histories still give terminal-circle jumps, including
coincident circles and cancellations. For arbitrary walks, determine
when the initial block can be chosen to give a surviving jump.
[Sharp walk and scope](walls-deep-program.md) ·
[Persistence](walls-deep-persistent.md) · [Branch criterion](walls-branches.md)

## 5. What changes beyond the current switch model?

Find the exact observability cost at odd budgets, where the reference
center change in the upper bound no longer drops out by evenness.
For mixed orders and other fields, first compute the weight and residue data and
the dimensions of the internal projections, then seek the corresponding
length tests and observation windows.
