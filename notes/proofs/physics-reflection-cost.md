# What hiding the reflected route costs on nine rows

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [nine-row erased cell](physics-cross-cell.md), hiding a fair
route permits five logical dimensions at zero error. At six the
least error is $1/3$, and at nine it is $8/9$. Here error means
the **unhalved trace norm** of the difference between the joint
environment and reference state and a product state.

## The physical comparison

Encode by any complex isometry $V:\mathbb C^K\to\mathbb C^9$.
Use the first route's packed row coordinates. The second reverses them
by $J$, and each route has a fixed erased word on this cell. The
dilation after encoding is
$W V=(\sqrt p\,|0\rangle\otimes I+\sqrt{1-p}\,|1\rangle\otimes J)V$.
Keep the route and the reference half of a normalized maximally
entangled input. Trace out the packed row to obtain $\rho_{ER}$.

For $1\le K\le9$, $0\le p\le1$, and $q=\sqrt{p(1-p)}$, Lean's
[ReflectionCost.minimum](../../TDCSG/Physics/ReflectionCost.lean)
proves

$$
\min_{V,\sigma}\left\|\rho_{ER}-\sigma\otimes I_K/K\right\|_1
=\frac{4q}{K}\max(0,K-5).
$$

The comparison ranges over all complex two-dimensional density matrices
$\sigma$. For $0<p<1$, `zero_iff` gives the exact threshold. At either
endpoint a single route suffices for all nine dimensions.

## Why the two signs matter

[erased_entries and difference](../../TDCSG/Physics/ReflectionCostCell.lean)
give the upper off-diagonal block $(qC-\sigma_{01}I)/K$ with
$C=(V^*JV)^{\mathsf T}$. Both $I+C$ and $I-C$ have rank at most
five by the five reversal orbits. Consequently each of $+1,-1$ occurs
at least $K-5$ times in $C$ when $K>5$.

Measure the reference in an eigenbasis of $C$ and the route in its
normalized sum and difference basis. The spectral expansion proves
[sum_abs_diag_le](../../TDCSG/Physics/ReflectionCostTest.lean), so
the sum of absolute measured differences bounds the trace norm from
below. For either route outcome, a pair of opposite eigenvalues gives
two readings separated by $2q/K$, regardless of the common shift
from $\sigma$. Adding both outcomes proves `test_bound`. The proof
works even if the positive comparison matrix has arbitrary trace.

For equality, take the middle row and the four normalized pair
sums as the five symmetric directions, followed by the four pair
differences. Use the first $K$ columns in the order of `encoder`.
The pure route state with amplitudes $\sqrt p,\sqrt{1-p}$ cancels the
common shift. The measurement diagonalizes the difference, and each
antisymmetric column costs $4q/K$ by `test_exact` and `attain`.

Choi, Kribs and Życzkowski describe
[Hermitian scalar compressions in Theorem 2.4](https://arxiv.org/pdf/math/0511278)
and [their use in quantum error correction](https://arxiv.org/abs/quant-ph/0511101).
The Lean proof derives its rank and trace estimates directly. The
minimum concerns this input and cell only. Worst-case recovery and
the optimum over the entire 191-row apparatus remain separate questions.
A next test is to bound the encoder mass outside this cell using the
small erased fibres before applying the two-sign estimate.

## Replay

The [checks](../../scripts/physics/ReflectionCost.lean) include a phase-sensitive
entry $-i/4$, a target with imaginary coherence, and the biased optimum
$32/45$ at $K=9$, $p=1/5$.

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.ReflectionCost
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/ReflectionCost.lean
~~~
