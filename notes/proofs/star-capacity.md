# Exact singleton-erasure capacity of the star table

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

On $m=d+1$ binary sites, take the words $P_t b$, where
$P_t=1^t0^{d-t}$, $0\le t\le d$, and $b$ is the last bit. The switch order runs up through
the prefix sites, flips the last site, runs back through the prefix
sites, and flips the last site again. Its $2m$ distinct words form the star
table. The maximum logical dimension with exact correction of every
known singleton erasure is one for $1\le m\le 6$, and two for
$m\ge 7$. The result allows arbitrary complex amplitudes on these
words in the full $m$-site register. Each erased site can have its
own decoder on the survivors. [Star table](../../TDCSG/Tiling/StarTable.lean)
· [Capacity theorem](../../TDCSG/Tiling/StarCapacity.lean)

## Upper bound and threshold

Write $A_t(b,i)$ for the amplitude at word $P_t b$ in logical
column $i$. The erased matrix units must compress to scalars on
the logical space. For a prefix site, the diagonal test for a one
sums $A_t^*A_t$ over a tail of the prefix lengths. Consecutive
differences isolate every $A_t^*A_t=c_t I$. The code normalization
gives $\sum_t c_t=1$. At least one scalar $c_t$ is nonzero,
and the rank of its matrix is at most two because there are two
words per fiber. The scalar-compression criterion is the singleton
case of the Knill–Laflamme condition. The decoder equivalence is
proved in the finite register used here.
[Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13)
· [Decoder equivalence](../../TDCSG/Tiling/DistanceRecovery.lean)

For a qubit each $A_t$ is square and $A_t A_t^*=c_t I_2$ as well.
At prefix site $x$ the only support pairs changed by raising that
bit are $(P_x b,P_{x+1}b)$. Hence $A_x^*A_{x+1}$ is scalar,
and $A_{x+1}$ is proportional to $A_x$ when $A_x\ne 0$.
Erasing the free bit gives a second constraint. The compressed
erased unit for $(a,b)$ is scalar, and its logical trace is
$\sum_t (A_t A_t^*)_{b,a}=\delta_{ab}$. Thus
$$
\sum_t \overline{A_t(a,i)} A_t(b,j)
  = \frac12 \delta_{ab}\delta_{ij}.
$$
The flattened $A_t$ span the four-dimensional space of matrix
entries. Choose four linearly independent ones. Their indices
cannot be consecutive, so four selected indices with three gaps
need at least seven positions. [Compression formulas](../../TDCSG/Tiling/StarCapacityBasic.lean)
· [Dimension and separation bounds](../../TDCSG/Tiling/StarCapacityUpper.lean)

## Encoder and matched experiments

Use $I/2,Z/2,X/2,XZ/2$ for the fibers at lengths $0,2,4,6$.
All other fibers have zero amplitude. The four matrices are
orthogonal under the entrywise inner product, so the free-bit tests
have the Gram entries above. At each prefix site the diagonal tests
sum scalar matrices and the off-diagonal tests vanish because
selected lengths are never consecutive. On each selected fiber
$A_t^*A_t=I_2/4$, so the columns are orthonormal. A single
computational word supplies dimension one at every width.
[Pauli encoder](../../TDCSG/Tiling/StarCapacityLower.lean)

At four sites the star and the common table both have eight
distinct words. Their maximum logical dimensions are one and two
under the same erasure model. The ordered four-site star is an exact
stable affine-cut menu and is installed by distinct registered
fivefold sensors at or above the necklace radius after a
non-relatively-dense exclusion is disclosed. These constructions
supply the word table. The encoder supplies the coherent
amplitudes. [Common-table capacity](pattern-capacity.md)
· [Switch synthesis](../../TDCSG/Tensor/SwitchSynthesis.lean)

Through three sites, there is a choice of taps and a fixed column
mask that realizes the entire star in a mechanical phase language.
From four sites onward, every choice fails even with a separate
phase for each row. The logical dimension is still one at widths
four through six. Seven is the first width where the star both
protects a qubit and has no mechanical realization. Both properties hold at every
greater width. [Mechanical classification](../../TDCSG/Tiling/StarTable.lean)
· [Downstream checks](../../scripts/tiling/StarCapacity.lean)
