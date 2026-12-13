# Least radii for a fixed coset budget

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix a rotation order $n>0$. If a switch walk with infinitely many distinct
centres is possible in at most $M$ cosets of a subgroup with a proper integer
height, **there is a least such radius**. That radius is algebraic over
$\mathbb Q$ of degree at most $2\varphi(n)$, independently of $M$. The result
still holds with any prescribed condition on the subgroup. If the condition
requires density in the plane, the degree bound improves to $\varphi(n)$.

At orders admitting an infinite group, the unrestricted minima decrease to
the critical radius as the budget grows. Whether a finite budget reaches the
limit is a separate question.

## What is fixed

Write $q=\exp(-2\pi i/n)$, $K=\mathbb Q(q)$ and $R=r_c(n)$. A switch walk
at radius $r$ has a phase $p\in\mathbb C$, pulled-back centres $a_i$ and
physical centres $c_i\in\{-1,1\}$ satisfying
$$
|p-a_i|\le r,\qquad q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i
$$
for some $k_i\ge0$ at every step. We require infinitely many distinct $a_i$.
For a finite $A\subset\mathbb C$ and an additive subgroup $H$, let
$W(A,H)$ be the set of radii admitting such a walk with all $a_i\in A+H$.
Both $A$ and $H$ are fixed here. The phase and walk may vary.

A proper integer height is an additive map $h:H\to\mathbb Z$ for which
joint bounds on $|z|$ and $|h(z)|$ leave only finitely many $z\in H$.
Given a predicate $P$ on subgroups, put
$$
U_M(P)=\bigcup_{\substack{|A|\le M,\ P(H)\\ H\text{ admits a proper height}}}W(A,H).
$$
Write $u_M(P)=\min U_M(P)$ **only when the set is nonempty**. In particular
$M=0$ gives no minimum. Lean uses zero for the real infimum of an empty
set, which lies below $R$ at orders admitting an infinite group. The
choice $P(H)\equiv (H=H_0)$ prescribes a subgroup while allowing the
representatives to vary. Taking $P$ always true gives the unrestricted
budget, still with the height condition.
[Prescribed cosets in Lean](../TDCSG/CriticalRadius/CosetWalkRadii.lean) ·
[Budget definition and monotonicity](../TDCSG/CriticalRadius/CosetBudget.lean)

## Finite transition patterns

A switch displacement belongs to the finite alphabet
$\Delta_n=\{0\}\cup\{\pm2q^j:0\le j<n\}$. Give the representatives distinct
labels from $1,\ldots,M$. Record a triple $(i,j,d)$ exactly when both labels
occur and
$$
d-(b_j-b_i)\in H,\qquad d\in\Delta_n.
$$
This records compatibility with the cover. The walk still has to satisfy
the physical switch equation and the common disk bound.

If a second cover allows every recorded triple, it supports every radius
of the first. Keep the labels, displacements and physical centres of the
walk. Translate the first centre to the second cover's representative of
its label, and translate the phase and all other centres by the same amount.
The relation for each successive triple keeps the offset in the second
subgroup. Translating preserves the disk bounds and infinite range.

Thus the pattern determines $W(A,H)$. There are only finitely many patterns
at fixed $n,M$, even over all subgroups and all choices of representatives.
The possible $U_M(P)$ are unions of subfamilies of this finite family, so
varying $P$ also gives only finitely many distinct sets of radii.
[Displacements](../TDCSG/CriticalRadius/SwitchDisplacements.lean) ·
[Transfer and finiteness](../TDCSG/CriticalRadius/CosetBudgetPatterns.lean)

## Why the minimum is attained

For fixed $A,H$, suppose walks exist at every $s>r$. At
$s_m=r+1/(m+1)$ take a walk with distinct states $(a_i,c_i)$, obtained
inside the original walk's range by finite branching. Label each state
by a representative, the physical centre and the outgoing exponent modulo
$n$. Compactness for words on this finite alphabet gives a limiting word
whose every prefix matches a witness of at least that length.

Sum the displacements starting at zero to obtain centres $x_i$. Each
matching prefix gives $x_i=a_i-a_0$ for that witness. Thus the states
remain distinct. The closed disks of radius $s_m$ about $x_0,\ldots,x_m$
have nonempty intersection for every $m$. These compact intersections
are nested, so a common phase works at radius $r$.

If $b_i$ is the limiting representative label interpreted in $A$, then
$$
x_i+b_0-b_i=(a_i-b_i)-(a_0-b_0)\in H
$$
in any witness matching through index $i$. Translate by $b_0$ to recover
the prescribed cover. This uses exact subgroup membership at each finite
stage and works even when $H$ is dense. No height is needed for this step.

Consequently each $W(A,H)$ is empty or a closed upper ray. The finite
union argument gives the same conclusion for $U_M(P)$, without any
topological assumption on $P$.
[Labelled compactness](../TDCSG/CriticalRadius/SwitchPrefix.lean) ·
[Attainment for fixed covers and budgets](../TDCSG/CriticalRadius/CosetBudgetAttainment.lean)

## Explicit representatives and generators

There is also a concrete finite list. Let $S_M$ be the sums of at most $M$
elements of $\Delta_n$, including zero. Translate a walk to start at zero
and follow its image in $\mathbb C/H$. Starting with representative zero,
take the first step into an unrepresented class and add its displacement
to the previous class's representative. Each addition accounts for a new
class, so at most $M$ representatives are needed and they all lie in $S_M$.

For each step with representatives $b,b'$ and displacement $d$, the
offset changes by $d+b-b'$. These changes belong to
$$
D_M=\{d+b-b':d\in\Delta_n,\ b,b'\in S_M\}.
$$
The integer span $J$ of $D_M\cap H$ lies in $H$. Every offset belongs
to $J$ by induction from zero. In particular $D_M\cap H$ contains a
nonzero element, since otherwise the walk has only finitely many centres.

Proper heights restrict to subgroups. If $P$ is preserved under passage
to subgroups, it suffices to consider subsets of $S_M$ of size at most
$M$ and subgroups generated by subsets of $D_M$. For a general predicate
the original $H$ may still be necessary. This finite list alone gives no
algorithm for deciding which covers admit an infinite walk at a given radius.
[Finite candidates in Lean](../TDCSG/CriticalRadius/CosetBudgetCandidates.lean)

The same candidate list works when $P$ requires density. Suppose $H$
is dense and has a proper height. If its subgroup $J$ covers a bounded
infinite set with finitely many cosets and is nondense, the line-cover
construction refines those cosets to a subgroup on one line inside $J$.
Some bounded part of that subgroup must be infinite. Inside $H$, any
subgroup with such a bounded infinite part has two noncollinear vectors
of height zero. This contradicts the line constraint, so $J$ is dense.
[Density of candidate subgroups](../TDCSG/CriticalRadius/DenseCosetBudgetCandidates.lean) ·
[Proper heights on dense subgroups](../TDCSG/CriticalRadius/DenseHeight.lean)

## Scaling a prescribed subgroup

Write $kH=\{kz:z\in H\}$ for a positive integer $k$. Any walk lying in
finitely many cosets of $H$ lies in finitely many cosets of $kH$, at the
same radius. Indeed, its image in $\mathbb C/kH$ has finitely many step
displacements. Two centres that are equal modulo $H$ differ in
$\mathbb C/kH$ by an element of finite order. The image of the walk
modulo these finite-order elements is therefore finite. A sequence
with finitely many step displacements lies in a finitely generated
subgroup, whose torsion subgroup is finite. It follows that the image
of the walk in $\mathbb C/kH$ is finite as well.

If $H$ has a proper height, every fixed budget $M$ fails for all
sufficiently large $k$, uniformly in the radius. A walk covered by at
most $M$ cosets of $kH$ would force some nonzero $d\in D_M\cap kH$.
Writing $d=kz$ bounds both the magnitude and the height of $z$ by those
of $d$. Properness leaves finitely many choices for $z$, and each nonzero
$z$ determines at most one $k$ for that $d$.
[Finite coverability and uniform exclusion](../TDCSG/CriticalRadius/CosetBudgetScaling.lean)

If $H\le 2\mathbb Z[q]$ and $n\ge 3$, the budget gives an explicit
obstruction. Among the first $2M+1$ distinct states of an injective
walk, two have both the same representative and the same physical
centre. Their pulled-back centres differ by $2kx$ for a nonzero
$x\in\mathbb Z[q]$. The disk bound gives $|x|\le r/k$, and each
complex embedding has $|\sigma(x)|\le 2M/k$ because the two states
are at most $2M$ switches apart. In the absolute norm, the given
embedding and its complex conjugate both contribute $|x|$. Taking a
square root gives, with $m=\varphi(n)/2$,
$$
k\le 2M,\qquad k^m\le r(2M)^{m-1}.
$$
[Cyclotomic scaling bounds](../TDCSG/CriticalRadius/CosetBudgetCyclotomicScaling.lean)

## Persistence within the prescribed cover

Choose a cover witnessing $u_M(P)=r$. Then $r=\min W(A,H)$ for this same
cover. A smaller radius for it would already meet the budget. The key is
to produce a smaller walk **in those cosets** whenever the contact
obstruction fails. An infinite group at a smaller radius alone would
give no contradiction if $r>R$.

Use the [strip graph](strip-persistence.md#the-coset-walk) on triples
$(b,z,c)$ with $b\in A$, $z\in H$ and $c=\pm1$. Its centre is $b+z$.
After possibly reversing the height, an infinite-range walk reaches
arbitrarily large heights. Conversely, from paths to unbounded heights
one obtains a single infinite-range walk by returning along the reverse
paths between excursions. The centre and the two finite labels determine
the vertex. Infinitely many vertices therefore give infinitely many centres.
[Unbounded paths](../TDCSG/CriticalRadius/StripPaths.lean) ·
[Coset graph and dense case](../TDCSG/CriticalRadius/CosetWalk.lean)

* **Dense $H$.** If reachable contacts could always be avoided by a
  perturbation of the phase, [strip persistence](strip-persistence.md#persistence-under-phase-perturbations)
  would give unbounded reach at some smaller radius in this graph.
  Hence three distinct contacts occur at a common phase, reachable from
  one source. Their differences are in $2\mathbb Z[q]$. Translating one
  contact to zero and solving the circumcentre equations puts $r^2$ in $K$.
* **Nondense $H$.** Translate by $-a_0$ so all centres belong to
  $2\mathbb Z[q]$. Refine the cover to finitely many cosets $B+J$ on
  parallel lines. The representatives in $B$ are actual translated
  centres and $J\le H$. Thus $B+J+a_0\subseteq A+H$ even if $|B|>M$.
  After dividing by a nonzero line direction in $2\mathbb Z[q]$, any
  common transverse motion would give unbounded reach at a smaller
  rescaled radius. Undoing the rescaling and translation gives a walk in
  the original cover. The obstruction to such motion gives either three
  contacts or opposing pairs. Eliminating the transverse coordinate gives
  a monic quadratic for $r^2$ over $K$.

[Refined line cover](../TDCSG/CriticalRadius/SmallShifts.lean) ·
[Motion obstruction](../TDCSG/CriticalRadius/LineWalk.lean) ·
[Contact equations](strip-persistence.md#degree-over-the-rotation-field)

## Degree and the limiting question

In both cases $r$ is algebraic. If $d=[K(r^2):K]$, then
$[K(r):\mathbb Q]\le 2d\varphi(n)$. A walk gives an infinite group, so
$n>2$ and $q$ is nonreal. The real field $\mathbb Q(r)$ is therefore a
proper subfield of $K(r)$, of index at least two. It follows that
$$
[\mathbb Q(r):\mathbb Q]\le d\varphi(n),\qquad
d\le2,\quad d=1\ \text{for a dense witnessing subgroup}.
$$
[Field degree calculation](../TDCSG/CriticalRadius/LineDegree.lean) ·
[Least radii in Lean](../TDCSG/CriticalRadius/BudgetPersistence.lean)

For the unrestricted budget write $u_M$ whenever defined. Assume
$n=5$ or $n\ge7$. Every walk gives an infinite group, and
[every radius above $R$ admits a finite cover](coset-threshold.md#why-every-larger-radius-has-a-uniform-bound).
Thus the minima exist for all sufficiently large $M$, are nonincreasing
there and converge to $R$ from above, allowing equality.

The [bounded prefix criterion](coset-threshold.md) preserves the exact
budget. An injective walk in $M$ cosets gives prefixes with at most $M$
labels. Conversely, following a limiting labelled word gives a walk
covered by at most $M$ cosets, even if the subgroup varies between
prefixes. Thus $u_M=R$ for some $M$ exactly when $R$ belongs to
`boundedCosetRadii n`.
[Prefix equivalence in Lean](../TDCSG/CriticalRadius/CosetBudgetPrefix.lean)

One can [fix a subgroup and seed](stable-shifts.md#coset-rays-with-a-fixed-subgroup)
that work at every $s>R$ with a finite cover depending on $s$. The
minima for this choice of subgroup likewise tend to $R$, with the phase
free in the minimization. Reaching $R$ requires a uniform bound on the
number of cosets as $s$ decreases to $R$. Fixing the subgroup does not
supply that bound. Nor does the degree bound prove algebraicity of the
limit. Decreasing sequences of rationals can already converge to a
transcendental number.

## Convergence under a subgroup restriction

Still assume the group is infinite at some radius. For any condition $P$
on the subgroup, the exact criterion is
$$
\lim_{M\to\infty}\inf U_M(P)=R
\quad\Longleftrightarrow\quad
\forall s>R\ \exists M,\quad s\in U_M(P).
$$
For the forward direction, $R\ge1$ means that every sufficiently late
infimum is positive, so its budget is nonempty. The corresponding minimum
eventually falls below $s$, and the same walk works at $s$. Conversely,
choose $t$ strictly between $R$ and $s$. If $t\in U_M(P)$, then
$R\le u_N(P)\le t<s$ for every $N\ge M$. This also proves eventual
nonemptiness. At orders for which every group is finite, every budget
is empty and the infima and $R$ are all zero.
[Convergence criterion and fixed subgroup](../TDCSG/CriticalRadius/CosetBudgetLimit.lean)

If $R$ were transcendental, the fixed subgroup $H_0$ above would give
the following conclusion for **every** $P$ admitting $H_0$. The minima,
once defined, would all be strictly greater than $R$ and algebraic of
degree at most $2\varphi(n)$. For each $s>R$ the interval $(R,s)$ would
contain infinitely many distinct minima. Indeed, eventually all minima
lie in that interval, and a finite set of such values would have a
positive gap from $R$. This applies both to $H_0$ alone and to the
unrestricted budget.
[Algebraic approximation theorem](../TDCSG/CriticalRadius/CosetBudgetApproximation.lean)
