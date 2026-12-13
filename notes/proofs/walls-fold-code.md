# Which information survives folding?

Eric Vergo and OpenAI GPT-6.3 Astra

[FoldCode](../../TDCSG/Walls/FoldCode.lean) uses the quantum threshold-sharing idea of
Cleve, Gottesman and Lo, [How to share a quantum secret](https://arxiv.org/abs/quant-ph/9901025).
All indices are modulo five. For logical input amplitudes $x_j$, the state is

$$
\frac{1}{\sqrt 5}\sum_{j,i} x_j |i,i+j,i+2j\rangle.
$$

Each pair of coordinates determines both indices, since multiplication by two
is invertible. Each single coordinate at fixed $j$ takes every value once.
The proof checks these counts and bijections for all three known erasure
locations. The theorem `placed_eq_encode` connects all three to this same
amplitude table. Its Knill–Laflamme matrix is $I/5$, the encoding is an
isometry and recovery works on every outer product $xy^*$, including
off-diagonal terms. This is a finite-dimensional model of erasure at a known
location. It makes no claim of correcting an unknown single-register error.

[FoldCodeGeometry](../../TDCSG/Walls/FoldCodeGeometry.lean) places the three
registers at the 125 distinct points

$$
2(P(\mathrm{shallowCenter})+\zeta^a)+\frac{c+1}{10}\zeta^b.
$$

The five addresses are deep vertices of weight two on either tiling side.
At disk radius at least $1/2$ the indicated charts are valid, sending each
point to $-1+((c+1)/10)\zeta^b$. These 25 coordinates distinguish $(b,c)$
and forget $a$. Although distinct raw addresses collide, the density matrix
formed by summing the five diagonal address blocks in the inverse charts
retains every logical outer product by `recover_folded`. This uses coherent
access to the surviving pair, including off-diagonal matrix entries.

[FoldCodeOrbit](../../TDCSG/Walls/FoldCodeOrbit.lean) checks the actual left
turn on each of these disk points. All directions at one radial level lie
in one orbit. Any classical orbit-invariant event therefore has probability
equal to the fraction of the five representative radii satisfying it,
independently of the normalized input. This argument permits coincidences
between orbits at different radii. Separately, tracing out direction after
address gives exactly $I/5$ on the radial register, so even an arbitrary
function of that matrix cannot recover every logical density matrix.
The classical event calculation and this second partial trace describe
distinct operations. Neither models an unspecified coherent orbit quotient.
