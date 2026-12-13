# Stability of a cut under two errors

Eric Vergo and OpenAI GPT-6.3 Astra

[The cut theorem](../../TDCSG/Tensor/RobustCut.lean) proves the bound of
[*Arithmetic tensor geometry*, §1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L424-L482).
The [statement](../../TDCSG/Tensor/MinorEnergy.lean) uses real coordinates.
The squared Frobenius norm is called energy. The grid condition means that
each entry is the stated scale times an integer.

Suppose the target has disjoint identity blocks of size $r$ accounting
for all its energy. If $T=Z+G+E$ with $Z$ on the $2^{-b}$ grid, $G$ on
the $2^q$ grid, $q>0$, and $E$ of relative Frobenius norm at most
$0\le\epsilon<1$, then

$$
\operatorname{rank} Z \ge
r(1-\epsilon^2)
\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
$$

1. Averaging over the blocks gives one with error energy at most
   $\epsilon^2 r$. On this block let $B=Z_0+G_0=I-E_0$.
   Each orthonormal vector in a basis of its kernel is fixed by $E_0$.
   [Bessel's inequality](../../TDCSG/Tensor/MinorKernel.lean) on each row
   gives $s=\operatorname{rank} B\ge (1-\epsilon^2)r$.
2. [Select](../../TDCSG/Tensor/MinorExistence.lean) independent spanning
   rows, then columns, obtaining a nonzero determinant $D$ of size $s$.
   In its [row expansion](../../TDCSG/Tensor/MinorGrid.lean), every
   nonzero term takes at most $R=\operatorname{rank}Z$ independent rows
   from $Z$. Consequently $2^{(q+b)R}D$ is an integer multiple of $2^{qs}$.
3. For the same minor, the [row Gram matrix](../../TDCSG/Tensor/MinorUpper.lean)
   has nonnegative eigenvalues with product $D^2$ and sum the energy of
   the minor. The Frobenius triangle inequality and the arithmetic and
   geometric mean inequality give $|D|\le(1+\epsilon/\sqrt{1-\epsilon^2})^s$.
   [Comparing](../../TDCSG/Tensor/RobustIdentity.lean) these bounds gives
   the result, using nonnegativity of rank when the numerator is negative.

## Wire products on two sites

[The two-site statement](../../TDCSG/Tensor/RobustWire.lean) and its
[proof](../../TDCSG/Tensor/RobustLimit.lean) give the wire conclusion of
[Corollary 1.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L261-L270)
for two sites. Each summand has one alphabet of size $d_j$, the product
of the individual wire sizes. The two arbitrary local complex maps are
matrices sharing that index. Concatenating their columns bounds the
rank by $\sum_j d_j$ because a nonzero real minor survives over the
complex numbers.

With $D^n$ shared target values, $b_n/q_n\to0$ and $\epsilon_n\to0$,
the retained fraction tends to one. For subexponentially many summands,
every $\eta>0$ and all sufficiently large $n$, some term satisfies
$\ell\log_2 d_j\ge n(\ell\log_2D-\eta)$, where $\ell$ is the distance.
The target is specified by its blocks at each power, allowing arbitrary
internal indices and zero padding. The result concerns one cut. Different
cuts can select different summands, so this argument alone does not
establish the many-site wire bound or existence of planar spectral systems.
