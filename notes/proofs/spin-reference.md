# Sharp recovery with an arbitrary finite reference

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

An isometry encodes one qubit into three. An adversary chooses one site
to erase and tells the receiver which one. The receiver chooses a decoder
before the reference, input or measurement is specified. The following
extrema over encoders and decoders are attained together by the
[six-word encoder](spin-flip.md), with a two-dimensional decoder environment.

| Guaranteed performance over all sites and finite references | Optimum | Lean theorem |
|---|---:|---|
| Largest lower bound on entanglement fidelity | $(2+\sqrt3)/4$ | `optimal_fidelity` |
| Smallest upper bound on a binary outcome probability gap | $(2-\sqrt3)/4$ | `optimal_gap` |
| Smallest upper bound on the full diamond norm of the channel difference | $(2-\sqrt3)/2$ | `optimal_diamond` |

Here and below, fidelity means the overlap with the initial pure joint
state, with no square root, as in
[Schumacher, §4.1](https://arxiv.org/pdf/quant-ph/9604023).
The probability gap is the absolute difference of acceptance probabilities.
For equally likely alternatives, the improvement in guessing success over
$1/2$ is half that gap. The [main theorems](../../TDCSG/Tiling/SpinReference.lean)
use the namespace `TDCSG.Tiling.SpinReference`.

## The channel and its tests

The [definitions](../../TDCSG/Tiling/SpinReferenceBasic.lean) use
`Distance.Decoder` on the entire surviving pair. The success flag is
classical. On success we discard the decoder environment, and on failure
we retain the entire failure output. Both sectors retain the reference.
The ideal channel is $X\mapsto(X,0)$. With erased label $e$, write
$A_{eb}$ for the successful amplitudes at environment label $b$ and
$C_e$ for the failure amplitudes. Suppressing tensor factors of identity
on the reference, `recovered` is
$$
X\longmapsto
\left(\sum_{e,b}A_{eb}X A_{eb}^*,\ \sum_e C_e X C_e^*\right).
$$
[Positivity](../../TDCSG/Tiling/SpinReferenceState.lean) holds on each
sector, and [trace preservation](../../TDCSG/Tiling/SpinReferenceConverse.lean)
holds for the sum, including on arbitrary complex matrices.
Every score includes failures. In particular an empty success environment
is allowed.

`state_iff` identifies the finite ensemble definition with positive
semidefinite matrices of trace one. A binary effect is specified by a
complex linear functional whose real part on $xx^*$ lies in
$[0,\|x\|^2]$ for every $x$. By `exists_pairing` and `effect_pairing_iff`
this tests the real quadratic form of a matrix $W$. Its Hermitian part
therefore lies between zero and identity. The two sectors have separate
effects. Only the diagonal blocks of a joint effect contribute on this
classical flag.

`Diamond` allows every complex input in the trace unit ball and a separate
dual contraction on each sector. The [dual calculation](../../TDCSG/Tiling/SpinReferenceDual.lean)
proves `traceBall_iff` in Lean,
$$
X\in B_1 \quad\Longleftrightarrow\quad
|\operatorname{tr}(XW)|\le1
\quad\text{for every }W\text{ with }\|Wx\|\le\|x\|\text{ for all }x .
$$
Indeed, evaluate a functional on matrix units to get the entries of $W$.
Its value on $xy^*$ is $\langle y,Wx\rangle$. Testing $y=Wx$
gives the contraction inequality, and Cauchy–Schwarz gives its converse.

For comparison with the singular-value definition in
[Watrous, §2](https://arxiv.org/pdf/0901.4709), the following identification
is written here. For $X=U\Sigma V^*$ every diagonal entry of $V^*WU$
has modulus at most one, so the pairing has modulus at most
$\operatorname{tr}\Sigma$. Taking $W=VU^*$ gives equality. On a direct
sum the two optimal contractions may be chosen independently, so the
dual output norm adds the two trace norms. Lean proves the dual formulation
directly. It does not need the singular-value identity or a theorem reducing
the reference dimension.

## Why the three extrema coincide after normalization

Let $F$ be the normalized Bell overlap at a given loss. The Bell input is
$(|00\rangle+|11\rangle)/\sqrt2$. Its projection on the successful sector
has probability $F$ by `pairState_test`, and has probability one in the
ideal experiment. This gives the fidelity upper bound $F$ and gap lower
bound $1-F$. For the full norm use the reflection $2P-I$ on success,
where $P$ is that projection, and $-I$ on failure. The trace terms
cancel by `recovered_trace`, giving $2(1-F)$. The three `bell_bound`
lemmas apply before optimizing. `obstruction` uses
`SpinFlip.worst_site` to choose the same site against every environment
and decoder. Even if each site attains just one of the three thresholds,
`rigidity` forces leakage $1/6$ at every site.

For the reverse bounds, the [matrix-unit calculation](../../TDCSG/Tiling/SpinReferenceChannel.lean)
uses the decoder from the [six-word channel check](../../scripts/reviews/SpinFlipReview.lean).
It has zero failure on reachable branches. The logical map sends $X$ to
$\lambda X+(1-\lambda)\operatorname{tr}(X)I/2$ with
$\lambda=(1+\sqrt3)/3$. Let $w=(2-\sqrt3)/12$. On any joint matrix
the [Pauli identity](../../TDCSG/Tiling/SpinReferencePauli.lean)
`sixWord_pauli` gives
$$
(\operatorname{id}-\mathcal R)(X)
=w\sum_{U\in\{X_{\rm P},Z_{\rm P},Z_{\rm P}X_{\rm P}\}}
       (X-UXU^*) ,
$$
on the successful sector, with zero failure. Here $X_{\rm P}$ flips the
logical bit and $Z_{\rm P}$ changes the sign of the one component.
Each conjugation preserves both states and the dual trace ball. Thus each
difference costs at most one in probability and two in trace norm.
The gap is at most $3w$, the full norm at most $6w$, and testing the
initial pure state gives fidelity at least $1-3w$. `PauliError.sharp`
checks saturation by the normalized Bell input at **each** site.

## Removing the site label in one convention

Here is a written calculation for the **fixed six-word encoder**.
After loss at $t$, always present the pair in cyclic order $t+1,t+2$
modulo three, without labels, to one common decoder. The best guaranteed
Bell probability in this convention is $(4+\sqrt3)/12$.

To see the obstruction put $\omega=e^{2\pi i/3}$,
$u=|01\rangle+|10\rangle$ and
$v=\omega|01\rangle+\omega^2|10\rangle$.
For erased-bit values zero and one, respectively, the logical zero
branches are $(u,|00\rangle)/\sqrt3$. The logical one branches are
$\omega^t(|11\rangle,v)/\sqrt3$. Averaging the site annihilates
the logical cross terms before any common decoder. Let $\rho_0,\rho_1$
be the resulting survivor states of the two basis inputs. The average
Bell probability is half the equal-prior probability of decoding the
basis label correctly, counting failure as incorrect.

For an effect $M$ reporting zero, the correctness probability is at most
$(1+\operatorname{tr}(M(\rho_0-\rho_1)))/2$. In an eigenbasis of the
difference the trace is bounded by the sum of the positive eigenvalues.
On $00,11$ the difference has entries $1/3,-1/3$. On the other block
it is $(uu^*-vv^*)/3$, with trace zero and determinant $-1/3$ since
$\|u\|^2=\|v\|^2=2$ and $\langle u,v\rangle=-1$. Thus the positive sum
is $(1+\sqrt3)/3$. Taking the positive spectral projector for $M$ and
its complement for one attains the bound. Output the measured basis
state, keeping the measured eigenvector index in a discarded environment.
The output is diagonal, so its Bell probability is the same at every
loss. This proves the stated value by comparison with the average.

## What a phase choice recovers

If we may choose the encoder, **all three disclosed optima are possible
without a site label in cyclic order**. Here is a written argument.
Keep precisely the same six basis words and change the phase of the
physical one at site $j$ by $\omega^{-j}$. A single excitation at $j$
now has amplitude $\omega^{-j}/\sqrt3$. Its complement picks up
$\omega^{-(3-j)}=\omega^j$, so its new amplitude is also
$\omega^{-j}/\sqrt3$.

Write the three factors in the order $t,t+1,t+2$. Both encoded
columns have acquired the same global factor $\omega^{-t}$ relative
to the order $0,1,2$. Tracing out the first factor gives the same
two-qubit channel for every $t$, including its action on logical
coherences with an arbitrary reference. Undo the phases at positions
$1,2$ of the loss-zero convention and use its decoder. This one
receiver attains all three bounds. Conversely a receiver with the
site label can simulate any such common decoder, giving the converse
from the disclosed case.

This uses only cyclic relabelling. For context,
[Ouyang](https://arxiv.org/abs/2102.02494) treats permutation-invariant
codes for exact deletion correction. Keeping survivors in increasing
order would transpose the outputs at a middle loss. Both cyclic
calculations here are written results pending Lean formalization.
Optimizing ordinary deletion and classifying all known-loss optimizers
remain open here.

## Reproduction

The [downstream script](../../scripts/tiling/SpinReference.lean) checks the three
extrema together, an exact Bell gap, arbitrary density matrices,
off-diagonal dyads and an all-failure decoder. Its axiom checks report
only `propext`, `Classical.choice` and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false scripts/tiling/SpinReference.lean
```
