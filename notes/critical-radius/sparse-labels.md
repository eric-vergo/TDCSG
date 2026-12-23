# Sparse transitions on critical switch walks

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix a nonzero order and a switch walk at its critical radius with infinitely
many pulled-back centres $a_i$. Give each position a label $\ell_i$ from
a finite set. Write $V$ for the number of labels used and $E$ for the
number of distinct triples
$$
(\ell_i,\ a_{i+1}-a_i,\ \ell_{i+1}).
$$
If $E\le V+1$, the critical radius is algebraic. If $E\le V+2$ and the
radius is transcendental, then $E=V+2$ and the centres with each given
label lie on a single line, with a common direction for all labels.
[Lean statements and proofs](../../TDCSG/CriticalRadius/SparseLabels.lean)

## Counting generators

Assign the first label representative $b_{\ell_0}=a_0$. When a step first
enters a new label, assign
$$
b_{\ell_{i+1}}=b_{\ell_i}+(a_{i+1}-a_i).
$$
The source may have appeared before, so its representative can differ
from $a_i$. Each transition has a fixed discrepancy
$b_{\ell_i}+(a_{i+1}-a_i)-b_{\ell_{i+1}}$. The first arrivals give
$V-1$ distinct transitions with zero discrepancy. Summing discrepancies
along a prefix gives $a_i-b_{\ell_i}$, so all centres lie in $V$ cosets
of a subgroup with at most $E+1-V$ generators. This argument works for
finite prefixes as well.
[Lean generator count](../../TDCSG/ForMathlib/LabelDisplacements.lean)

Any two generators lie in a subgroup with an integer height such that
bounding both the absolute height and the norm leaves only finitely
many elements. The same holds for three generators when two are
nonparallel. Indeed, the independent pair spans a lattice. If a positive
multiple of the third belongs to that lattice, dividing the lattice basis
by the multiplier accommodates all three. Otherwise the coefficient of
the third generator gives the height. For two collinear generators, adjoin
a perpendicular vector to apply the three-vector argument.
[Lean height construction](../../TDCSG/CriticalRadius/SmallGenerators.lean)

The [finite coset cover theorem](../../TDCSG/CriticalRadius/LineWalk.lean)
then gives algebraicity. In the remaining case all discrepancies are
parallel, so the cosets lie on parallel lines. The finite prefix argument
also combines with [local escape](../../TDCSG/CriticalRadius/LocalEscape.lean).
At a transcendental critical radius, for any fixed finite alphabet there
is a single window length such that every labelling of every window of
that length on every injective critical ray has $E\ge V+2$.

## Recurrent blocks

Take a finite alphabet whose letters determine the displacement, such as
the displacement alone or the pair of physical label and displacement.
Let $p(k)$ count the length-$k$ blocks occurring infinitely often. For
fixed $k$, discard a finite prefix so that exactly the recurrent blocks
of lengths $k$ and $k+1$ remain. A length-$(k+1)$ block determines the
transition from its prefix to its suffix, giving $V=p(k)$ and
$E\le p(k+1)$. Lean proves algebraicity when $p(k+1)\le p(k)+1$,
and algebraicity or a finite parallel line cover when
$p(k+1)\le p(k)+2$. The discarded prefix adds at most finitely many
parallel lines.

The [written interval argument](interval-cycle-rank.md#application-to-recurrent-signed-switch-words)
also treats the remaining collinear case for signed words. That step
is outside these Lean theorems. The criteria leave open whether a walk
of the required low complexity exists at every unresolved order.
