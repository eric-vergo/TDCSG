# Simultaneous ranks over fields and modulo an integer

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Independent review and exact checks](referee-report-gates-fields.md)

## What Lean proves

Use the [shared tensor](../../TDCSG/Tensor/Shared.lean) $Y$ on finite
occurrences with finite nonempty alphabets. One assignment to the labels
gives one occupied address, with coefficient one. Unused labels are
ignored. When occurrences belong to physical sites, pull the cuts back
along the site map. Choose one cut $S_j$ per summand, all disjoint or
nested in pairs. Write $D_S$ for the product of the sizes of the alphabets
meeting both sides, exactly the rank of $Y$ there. Then

$$
 \sum_j \frac{\operatorname{rank}(T_j)_{S_j}}{D_{S_j}}\ge 1
$$

holds for $Y=\sum_jT_j$ over **every field**. In characteristic zero
it still holds for $Y=\sum_jT_j+G$ with $G$ entrywise in $n\mathbb Z$
for any fixed integer $n\ge2$. Individual summands need no integrality
or size bound. For $m\ge1$ summands one of them has rank at least
$D_S/m$ simultaneously on every cut of the family. Otherwise choose
a violating cut for each term. See [assigned_exact](../../TDCSG/Tensor/LaminarFieldEstimate.lean)
and [assigned_mod, recovery_exact and recovery_mod](../../TDCSG/Tensor/LaminarField.lean)
in `TDCSG.Tensor.Laminar.Arithmetic`.

This gives the same tree price loss $L\log_2 m$ as the
[ordinary norm theorem](tensor-laminar.md) at zero norm error.
Indeed [site restrictions](../../TDCSG/Tensor/SharedRestriction.lean)
only decrease ranks, so multiply the logarithmic bounds for that
one term by the nonnegative edge lengths and sum. Here $L$ is
the total edge length. This price deduction
is written here. The [crossing obstruction](../../TDCSG/Tensor/LaminarCrossing.lean)
already applies to exact identities over the complex numbers.

## Proof in Lean

Use a multiplicative nonarchimedean size $v$, so $v(x-y)\le\max(v(x),v(y))$.
An integral entry has size at most one, a unit has size one, and size
strictly below one means zero after reduction. The trivial size suffices
for exact identities. For divisible error, the integer subring is a copy
of $\mathbb Z$, so its ideal $(n)$ is proper. `exists_place` applies
Mathlib's `Ideal.image_subset_nonunits_valuationSubring` to make every
element of that ideal vanish on reduction, even for composite $n$.

1. Give each address a [vector weight](../../TDCSG/Tensor/LaminarFieldWeight.lean).
   For each ordered pair of occurrences of a common label, take the
   difference of their integer alphabet indices. Order the vectors
   lexicographically. Shared addresses have weight zero. A row contributes
   the part from its side. Two shared addresses tied in row weight agree
   on every crossing label, by looking at a pair straddling the cut.
   Under uniform independent label sampling, a prescribed row weight
   therefore has probability at most $1/D_S$. Internal and unused
   labels cause no loss in this bound.
2. Maintain the current sum $X$ integral, with positive-weight entries
   zero after reduction. Initially this holds for $Y-G$ and every
   shared address is a unit. Choose a nonzero term of smallest assigned
   cut cardinality and a nonzero column $f$ there. [Choose a pivot](../../TDCSG/Tensor/LaminarFieldPivot.lean)
   $r$ maximizing $v(f_r)$, breaking ties by **largest** row weight.
   In every term subtract $f_a/f_r$ times row $r$ from row $a$.
   This [strictly drops](../../TDCSG/Tensor/LaminarFieldAction.lean)
   the chosen rank by clearing a column. Every other active cut contains
   the acting region on one side, so its rank cannot increase.
3. All multipliers are integral. A unit multiplier reads from a row
   at least as heavy. Hence positive weights still vanish on reduction.
   A unit at a shared address can disappear only on a tie with $r$.
   Thus the fraction lost is at most $1/D_S$ per unit of rank dropped.
   [Induct on total assigned rank](../../TDCSG/Tensor/LaminarFieldEstimate.lean).
   At termination no unit remains. More generally `fraction_bound`
   lower bounds the budget by the initial unit fraction for any sum
   satisfying the same two conditions.

## Two errors in Lean

Allow also $E$ with entries in $2^{-b}\mathbb Z$ and
$\|E\|_F\le\epsilon\|Y\|_F$. In the usual grid model this mesh follows
by subtracting the other terms. Charge $E$ as one more summand on any
available cut $U$. The original sum of ratios is at least

$$
 1-\frac{\operatorname{rank}(E)_U}{D_U}
 \ \ge\ 1-\frac{4^b\epsilon^2\|Y\|_F^2}{D_U}.
$$

The rank is bounded by the number of nonzero entries, each costing
at least $4^{-b}$ squared norm. [recovery_rank and recovery_grid](../../TDCSG/Tensor/LaminarFieldGrid.lean)
give the simultaneous conclusion with these fractions divided by $m$.
[Examples](../../TDCSG/Tensor/LaminarFieldExamples.lean) use an eleven-valued
diagonal and two terms. One has all three singleton ranks at least six
over the two-element field, or at least five with $G$ divisible by four,
$b=1$ and $\epsilon=1/4$. The latter bound is sharp.

### Why five cannot be raised to six (written)

Use symbols $0,\ldots,10$. Set $E_{011}=E_{122}=1/2$ and $G_{200}=4$,
with all other error entries zero. Then $\|E\|_F^2=1/2\le11/16$.
Divide $Y-E-G$ into two terms according as the last symbol is at most
five or at least six. In the first singleton flattening, look at rows
$0,1,2$ and columns $(0,0),(1,1),(2,2)$ of the first term. This gives

$$
 \begin{pmatrix}
 1&-1/2&0\\
 0&1&-1/2\\
 -4&0&1
 \end{pmatrix}.
$$

Its determinant vanishes and the leading two-by-two minor is one.
The remaining three diagonal entries give total rank five. The second
term also has rank five there. Thus even when both terms are on the
half-unit grid, the ordinary norm factor $1-\epsilon^2$ can fail in
the presence of a divisible error. It would require rank at least
$\lceil 11(1-1/16)/2\rceil=6$ on all three cuts.

## Growing grid precision by sampling alphabets (written)

Keep the dyadic mesh and norm bound on $E$ above. Suppose a cut $U$
compatible with all the assigned cuts splits **every** used label. Delete unused
labels. Put $h$ equal to the number of labels, $N=\|Y\|_F^2=D_U$,
$G\in2^q\mathbb Z$ entrywise with $q\ge1$, and $0\le\epsilon<1$.
Set $A=2^{b+1}-1$. For every $0<s\le1$ the assigned budget satisfies

$$
 \sum_j r_j/D_{S_j}\ge
 s^h\left(\frac{1-\epsilon^2}{A}-s4^b\epsilon^2\right),
 \qquad r_j=\operatorname{rank}(T_j)_{S_j}.
$$

Keep each alphabet symbol independently with probability $s$, using the
same subset at all occurrences of that label. Coordinate restriction
does not increase any rank. For nonempty retained alphabets let $N'$
and $D'_S$ be the new counts and $B=\sum_j r_j N'/D'_{S_j}$. Let $R$
count surviving nonzero entries of $E$ outside the shared addresses.
For each $t=-b,\ldots,0$ let $a_t$ count surviving shared addresses
where $1-E$ has 2-adic order $t$ (exponent of two, with zero of
infinite order). Then

$$
 a_t\le B+R+\sum_{u<t}a_u .
$$

Indeed add back the off-support error and subtract the values $1-E$
on earlier levels, charging both corrections at $U$. Their combined
rank is at most $R+\sum_{u<t}a_u$. Scale everything by $2^{-t}$.
The remaining sum is integral at a place over two, supported after
reduction on shared addresses and a unit exactly at level $t$.
Here odd integers are units by Bézout and $2^{-t}G$ vanishes.
Apply `fraction_bound` and multiply by $N'=D'_U$.

Iterating gives $\sum_t a_t\le A(B+R)$. Every shared address with
$|E|<1$ is counted since $2^b(1-E)$ is an integer strictly between
zero and $2^{b+1}$. At least $(1-\epsilon^2)N$ such addresses existed
before sampling and each survives with probability $s^h$. Off-support
addresses require at least $h+1$ distinct label-symbol pairs. Thus
$\mathbb E R\le s^{h+1}4^b\epsilon^2N$. Write $N'/D'_S$ as the product
of retained sizes of labels not split by $S$, including on outcomes
with an empty alphabet where the counting inequality is automatic.
Its expectation is at most $N/D_S$. Taking expectations proves the claim.

Choose $s=(1-\epsilon^2)/(2A4^b)$. For powers at fixed sites, group
each label's copies into a single tuple. With $b=o(k)$ at power $k$,
$\epsilon\to0$ and $\log m=o(k)$ the logarithmic loss is $o(k)$.
Indeed the retained fraction before division by $m$ is at least
$\rho=s^h(1-\epsilon^2)/(2A)$. Thus $\log_2(m/\rho)=o(k)$ since
$h$ stays fixed. One actual source pays the tree price up to
$L\log_2(m/\rho)$ by the same site restriction argument as above.
This gives the asymptotic price bound in this regime, including
the [one-support planar case by uncrossing](tensor-laminar.md#uncrossing-and-an-exact-polygon-criterion-written).
It uses no growth of $q$. The unrestricted [wire question](tensor-cuts.md#research-target-for-different-wire-profiles)
allows $b/q\to0$ even with $b\ge k$. Also, labels internal at $U$
multiply the correction cost by $N'/D'_U$, potentially exponential.
Three independent wires on a triangle have no site cut splitting all
three. Controlling this factor and replacing the iteration over $b$
levels by a bound sensitive to $q$ remain open.
