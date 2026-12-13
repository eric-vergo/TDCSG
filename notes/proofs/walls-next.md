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

## 6. How many tags does a bounded patch require?

Fix $r\ge2$ and restrict the input to the entire radius-$R$ disk, including
points between vertices. Minimize the alphabet size of a tag that, together
with the folded coordinate, identifies the input uniquely. Allow free
choice among valid charts. Compare this optimum with the cost for a
specified selector. In the latter case it is the largest fibre size,
since tags can be reused between fibres.

First seek bounds proportional to $R^2$ for fixed $r$. The doubled deep
vertices furnish many inputs but only a bounded number of possible
outputs by [finite displacement](walls-folding.md). Conversely, using
every relevant chart as a tag costs at most the number of centres in the
radius-$(R+r)$ disk. Sharpen both constants and test whether a limit exists.
For finite samples, allow each output a capacity equal to the number of
tags and look for a matching of inputs to their admissible outputs.
Determine when this finite criterion controls the full disk.

## 7. How much does a length bound change recovery?

In [the point code](walls-fold-knill-laflamme.md) replace all errors by
the finite list of disk words of length at most $L$, counting generators
and inverses. The off-diagonal test concerns collisions between images of
two points. The diagonal test concerns words $h^{-1}g$ of length at most
$2L$. At any fixed $L$, remove the finitely many pulled test circles and
the isolated coincidences of distinct affine branches. Near a remaining
point, two branches agree everywhere or have disjoint images of a
sufficiently small ball. Formalize the resulting finite-length codes at
and above $S=2\sqrt{4-\sqrt5}$. Bound the minimum separation
of the error images at a prescribed alphabet size, optimizing the point
placement. How fast must the best tolerance shrink as $L$ increases?

## 8. Can a stabilizer move every other point infinitely often?

For $r\ge S$ write $H_q=\{g\in G_r:gq=q\}$ and take distinct $p,q$
in the closed disk union. **Conjecture.** The orbit $H_q p$ is infinite.

A first goal is $|H_q p|\ge5$. In the
[stabilizer argument](walls-fold-stabilizer.md) try assuming only that
each conjugated disk turn fixing $q$ fixes $p$. Conjugation preserves
that hypothesis after every common step. If a turn genuinely moves $p$,
it must move $q$. In the exceptional case where $p$ is the centre, the
companion's distance to it stays fixed even if only the companion turns.
Thus the distance estimate and transfer of valid words should still
force $p=q$. Its contrapositive supplies a conjugated turn fixing $q$
and moving $p$ in a five-cycle. Next test whether finitely many points
can form an invariant set for all such conjugates.

## 9. Can superposed codewords evade the point obstruction?

For a code with finite support $F$ choose $q\in F$ with nonzero
projection onto the code. If the conjecture in Section 8 holds, each
condition $gp=t$ for $p\in F\setminus\{q\}$, $t\in F$ excludes at most
one coset of an infinite-index subgroup of $H_q$. Prove or apply the
finite coset covering lemma to obtain a single $g\in H_q$ avoiding all
these conditions. On $F$, the compressed permutation then equals the
rank-one projector onto $q$. Its compression to the code is nonzero
of rank one, contradicting the scalar Knill–Laflamme equation in
dimension at least two.

For arbitrary square-summable superpositions, approximate a finite
orthonormal family by finite supports containing $q$. Estimate the
compression error uniformly over all permutations using preservation
of norm. This would extend the obstruction beyond finite support.
Check each step for the point basis with counting measure before
considering a different Hilbert space.

## 10. Can one correct address erasure and an unknown word together?

Model the errors as the maps obtained by fixing an address in the
encoded amplitude table and then applying an arbitrary disk permutation
to the surviving coordinate. For a fixed address the five logical basis
symbols in [the three-register code](walls-fold-code.md) give a point code
up to the common amplitude factor. This gives a necessary test for joint
recovery. Also check the off-diagonal equations between different
addresses. Below $S$ try placing all 25 surviving labels on one
[common-syndrome segment](walls-fold-syndrome.md). Their pairwise disjoint
orbits could remove cross-address collisions, while the common
stabilizer makes the diagonal equations independent of the logical
symbol. Verify injectivity after unfolding and distinguish freely
chosen placements from the two specific placements in Section 12 of
[the article](../walls.md#12-what-survives-erasing-an-address).
