# A common receiver for one unlabelled qubit loss

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

An isometry encodes one qubit in three. A receiver with a finite
environment is fixed before an adversary chooses which qubit to lose.
The receiver gets two ordered qubits and no site label. **The order
matters even with the same six words, magnitudes and phases.**

| Experiment | Best guaranteed Bell overlap | Worst-input fidelity | Binary gap | Full diamond norm |
|---|---:|---:|---:|---:|
| Cyclic order, optimized over all encoders | $(2+\sqrt3)/4$ | $(2+\sqrt3)/4$ | $(2-\sqrt3)/4$ | $(2-\sqrt3)/2$ |
| Increasing order, fixed rephased encoder | $1/2$ | $1/2$ | $1/2$ | $1$ |
| Cyclic order, fixed original encoder | $p=(4+\sqrt3)/12$ | $p$ | $1-p$ | $2(1-p)$ |

Lean proves the first two rows and the Bell column throughout.
The last three cells are a **written corollary** below. Each row has
one receiver attaining all its entries. Maximize the first two scores
and minimize the last two.

## Register and tests

In [HiddenSpinBasic](../../TDCSG/Walls/HiddenSpinBasic.lean), the
namespace is `TDCSG.Walls.HiddenSpin`. Write $t$ for the lost site.
The code `cyclic V t` expresses the input in slots $(t,t+1,t+2)$
modulo three. Erase slot zero. For `increasing`, the retained slots
instead list the surviving original indices in increasing order.
This differs exactly at $t=1$. The decoder acts on the same space
`Kept 0` in every case. In `Possible` the choice of environment and
decoder precedes the universal quantifier over $t$.

Use the [reference tests](spin-reference.md) with squared overlap
as in [Schumacher, §4.1](https://arxiv.org/pdf/quant-ph/9604023)
and the full completely bounded trace norm in dual form, compare
[Watrous, §2](https://arxiv.org/pdf/0901.4709). The successful
output discards the decoder environment. A classical flag separates
the entire failure register. Both retain every finite reference.
Fidelity tests every pure joint state. Binary effects test every
density matrix. The norm permits non-Hermitian inputs. Bell overlap
is the success-sector fidelity for one normalized Bell pair.

## Cyclic order

Let $\omega=(-1+i\sqrt3)/2$, $q=1/\sqrt3$, and $e_j$ denote a
single excitation. The [original code](spin-flip.md) assigns
amplitude $q$ to $e_j$ in column zero and $q\omega^j$ to its complement
in column one. Apply $\operatorname{diag}(1,\omega^{-j})$ at site $j$.
On the complement this contributes $\omega^j$, so both columns now
have amplitude $q\omega^{-j}$ at their corresponding words.
See `isCode`, `amplitude` and `support` for orthonormality, amplitudes
and exact equality of the support with the six masked switch rows.

By `cyclic_encoder` both columns acquire the same factor
$\omega^{-t}$ in the local slots. At loss zero we only need to undo
the phases on the two surviving slots. Compose this fixed operation
with the loss-zero receiver for the original code.
[HiddenSpinChannel](../../TDCSG/Walls/HiddenSpinChannel.lean),
`recovered_eq`, proves equality with the disclosed loss-zero map
on every joint matrix, including the failure sector, for any base
receiver. Thus `attain` uses one binary environment for the three
guarantees. For comparison, [Ouyang, Fact 1](https://arxiv.org/pdf/2102.02494)
uses full permutation invariance to reduce deletion to erasure.
A common cyclic character suffices in this ordered experiment.

For any encoder, `gram_cyclic` identifies the erased matrix entries
with those at the physical loss $t$. The disclosed leakage obstruction
therefore still selects a site before the receiver. Apply the Bell
projection and reflection bounds from the disclosed experiment.
This gives `optimal_fidelity`, `optimal_gap` and `optimal_diamond`.

## A pair of overlapping branches

Write the two columns in erased-bit order zero, one as $(x,w)$ and
$(z,y)$. For both codes at site zero,
$$
\|x\|^2=\|y\|^2=\|x+y\|^2=2/3,\qquad
\|w\|^2=\|z\|^2=1/3.
$$
Let $P_i$ be the successful output component at letter $i$, valued in
the discarded environment. Then $\sum_i\|P_i u\|^2\le\|u\|^2$ and
$$
4F=\|P_0 x+P_1 z\|^2+\|P_0 w+P_1 y\|^2 .
$$
These are `six_shape`, `encoder_shape`, `read_le` and `bell_cut`
in [HiddenSpinBranches](../../TDCSG/Walls/HiddenSpinBranches.lean).

## Increasing order on the rephased encoder

Up to a common phase the middle loss interchanges $x,y$ while keeping
$z,w$ fixed, by `cut_increasing`. Add the two Bell formulas at losses
zero and one. For each pair of terms use
$$
\|a+c\|^2+\|b+c\|^2
\le \|a\|^2+\|b\|^2+\|a+b\|^2+3\|c\|^2 ,
$$
whose slack is $\|a+b-c\|^2$. Take $(a,b)=(P_i x,P_i y)$,
with $c=P_1 z$ for $i=0$ and $c=P_0 w$ for $i=1$. The sum is
bounded by $2/3+2/3+2/3+3(1/3+1/3)=4$.
Hence $F_0+F_1\le1$. In particular the optimum cyclic decoder
has $F_1\le(2-\sqrt3)/4$ in increasing order. See
[HiddenSpinSwap](../../TDCSG/Walls/HiddenSpinSwap.lean),
`increasing_bound` and `increasing_obstruction`.

For equality give the antisymmetric combination a quarter turn.
Use output kets labelled by letter and one environment bit. In the
ordered basis $|00\rangle,|11\rangle$, send $x,y$ to the columns of
$$
\frac12\begin{pmatrix}q+i&q-i\\q-i&q+i\end{pmatrix}.
$$
Send $w,z$ to $q|01\rangle,q|10\rangle$ respectively.
These images have the original Gram matrix. In either orientation
the channel on a logical matrix $M$ is
$(M+\operatorname{tr}(M)I)/3$, with zero failure. In
[HiddenSpin](../../TDCSG/Walls/HiddenSpin.lean), `increasing_pauli`
gives the joint-matrix identity with weight $1/6$ on each of the
three nonidentity Pauli conjugations. Its difference from the ideal
is $2(2+\sqrt3)$ times the disclosed optimum channel difference.
This proves `increasing_attain` and `increasing_optimal`. The
optimum over **all** encoders in increasing order remains open here.

## Fixed original encoder in cyclic order

By `cyclic_original`, column one alone acquires $\omega^t$.
The average over $t$ cancels every cross term in the Bell formula.
For either projection $P$ put $a=Px$, $b=Py$. Expanding
$\|\sqrt3(a+b)-(a-b)\|^2\ge0$ gives
$$
2\sqrt3(\|a\|^2-\|b\|^2)
\le3\|a+b\|^2+\|a-b\|^2 .
$$
Apply this at $P_0$ and in reverse order at $P_1$. The summed
right side is at most $3\|x+y\|^2+\|x-y\|^2=4$.
Together with the sum of all four squared norms being at most $4/3$,
this yields $\|P_0x\|^2+\|P_1y\|^2\le(2+\sqrt3)/3$.
The other branches add at most $2/3$. Divide by four for the bound $p$.

For equality replace $i$ by $1$ in the preceding two-column matrix,
keeping the assignments for $w,z$, and copy the output letter into
a fresh discarded bit. The environment has dimension four.
[HiddenSpinFixed](../../TDCSG/Walls/HiddenSpinFixed.lean) proves
`original_attain` at each site and `original_optimal` for the common
receiver.

**Written corollary.** With the copied letter the output is diagonal.
Each branch maps the two inputs to disjoint output coordinates before
the copy, so logical coherences give zero after tracing the environment.
Each input letter is correct with probability
$q^2+(1+q)^2/4=2p$. The map therefore mixes the identity and $Z$
with weights $p,p$, and $X$ and $Y$ with weights $1/2-p,1/2-p$.
The total nonidentity mass is $1-p$. With any reference, each unitary
changes a probability by at most one and costs at most two in full
trace norm on the unit ball. The Bell test forces all three matching
bounds. This argument leaves the original encoder in increasing
order unresolved.

## Reproduction

The [public script](../../scripts/walls/HiddenSpin.lean) checks the optimized
cyclic guarantees, sitewise equality on arbitrary joint matrices,
the strict phase comparison, the middle-loss penalty and the full
range of increasing-order guarantees on the rephased encoder.
Every printed axiom list contains only `propext`, `Classical.choice`
and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/walls/HiddenSpin.lean
```
