# Ancilla dimension for a readable recovery flag

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Work with one fixed finite decoder on the visible register after the record
has been erased in full. The logical output has dimension $K\ge 1$. Let
$V$ have one column per pair of erased basis coordinate and input letter.
A column is the vector of visible coefficients for that pair. The visible
blocks are orthogonal across letters, so $V^*V=\bigoplus_i\rho_i$ in the
Gram convention, with $\rho_i$ the transpose of the physical erased
marginal. For normalized input letters each block has trace one. The
decoder is an isometry on the full $D$-dimensional visible input, including
unused directions. Its ancilla has orthogonal sectors of dimensions $s$
and $f$, and the decoder reads success by measuring this partition.

## Cost for a prescribed success marginal

With $S$ the erased Gram block of the common success amplitude, the exact
conditions for a decoder with this split are
$$
 0\le S\le\rho_i\quad(\text{every }i),\qquad
 \operatorname{rank}S\le s,\qquad
 \sum_i\operatorname{rank}(\rho_i-S)\le Kf,\qquad D\le K(s+f).
$$
Success on the matrix unit $|i\rangle\langle j|$ has weight
$\operatorname{tr}S$ and preserves that matrix unit. The same equality
holds entrywise with an arbitrary untouched reference. The diagonal
matrix units force all wrong logical output amplitudes on success to
vanish. The off-diagonal matrix units force the correct-output environment
amplitudes to coincide, since their squared norms and mutual inner
products are the same.

The success coefficient matrix is a repeated copy of a single Gram
factor of $S$. The failure coefficient matrix has Gram blocks $\rho_i-S$.
Each positive semidefinite matrix admits a Gram factor whose number of
rows equals its rank, by keeping the nonzero rows in a spectral square
root. This constructs the required success and failure amplitudes. Stack
them to match $V^*V$, then transport the occupied coefficient span by an
isometry and extend to all visible inputs. The dimension inequality
$D\le K(s+f)$ supplies that extension. The least total budget is
$$
 \max\left\{\left\lceil D/K\right\rceil,
 \operatorname{rank}S+\left\lceil
       K^{-1}\textstyle\sum_i\operatorname{rank}(\rho_i-S)
 \right\rceil\right\}.
$$

If the failure amplitudes keep the letter on the occupied coefficient
span, the rounded average becomes $\max_i\operatorname{rank}(\rho_i-S)$.
If the entire input is a supplied direct sum of letter blocks of widths
$D_i$ and the decoder must preserve every block, each width must satisfy
$D_i\le s+f$. Under the global dimension inequality the isometry can send unused
directions from a large input block into available output dimensions for
another letter.

The main signatures are `achievable_iff`, `atBudget_iff`,
`retainsOnCode_iff` and `retainsOnInput_iff`.
The channel bridge is `achievable_successEntry_iff`, with untouched
references checked by `success_reference`.
[Budget proof](../../TDCSG/Physics/FlagBudget.lean) · [Flag readout](../../TDCSG/Physics/FlagBudgetReadout.lean)

## Sharp jump for commuting records

Let $d=K\ge 2$ and $0<c<t$ with $(d-1)c+t=1$. Let $\rho_i$ be diagonal
with diagonal weight $t$ at $i$ and $c$ elsewhere. The visible realization
has $D=d^2$ and diagonal square roots on its letter blocks. Write
$q=(d-1)/c+1/t$. The optimal success probabilities are
$$
 p_d=d/q,\qquad p_{d+1}=dc,\qquad p_d<p_{d+1}.
$$
For $b=d$ the decoder is a square isometry. Its success rows on letter $i$
are $C\rho_i^{-1/2}$ for the shared $C$, so
$C\rho_i^{-1}C^*=I_s$ for every letter. The inverse weight at $i$ differs
from that on the other coordinates. Subtract two of the equations to see
that all products $C_{ai}\overline{C_{bi}}$ are independent of $i$.
Substitute in one of the equations to obtain
$C_{ai}\overline{C_{bi}}=\delta_{ab}/q$. Thus $s\le 1$, and positive
success has all coordinates of its single row nonzero and the same
absolute value. Taking the row with every entry $1/\sqrt q$ attains
$d/q$. Indeed $X_i=C\rho_i^{-1/2}$ is a unit row, and the complement of
$X_i^*X_i$ is a projection of rank at most $d-1$. Multiplication by
$\rho_i^{1/2}$ gives a failure factor with that rank bound. In particular,
restricting the success marginal to be diagonal forces probability zero
at $b=d$.

For $b=d+1$, take $S=cI$ and one failure direction per letter. Since each
coordinate is unboosted on another letter, every diagonal of any feasible
$S$ is bounded by $c$. This bounds the trace for all budgets. At equality
the residuals have zero diagonal wherever the original weight was $c$.
A positive semidefinite matrix with a zero diagonal entry has a zero row
and column there, so the maximizer is uniquely $cI$. For
$c=(1-\lambda)/d$, $t=c+\lambda$, $0<\lambda<1$, the ratio between the two
optima is $1/(d-1+c/t)$. The uniqueness and ratio follow by these written
arguments. Lean checks the optima, strict inequality and diagonal
restriction. [Sharp example](../../TDCSG/Physics/FlagBudgetSharp.lean)

## Relation to selector measurements

In the loop-product construction the retained coherent letter labels
and the removed pure selector labels also give orthogonal visible blocks.
If two of the removed states are nonparallel, their rank-one supports
intersect trivially, so the only common positive success marginal is zero.
A positive suboperator of either rank-one matrix is supported on its
line, by testing vectors in the kernel. This written application holds
even when the optimal selector errors distinguish both components of
the loop product. The selector optimum uses access to the prepared
labels. The erased decoder receives the retained coherent letter labels
and can measure its own ancilla.
[Selector errors](physics-cyclic-selector.md)
