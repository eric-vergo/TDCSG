# A quantum memory from two six-bit records

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

**One logical qubit can survive the loss of any one known site in six.**
A second construction on a ring of $12m$ qubits, $m\ge 1$, survives any
known contiguous burst of at most $2m+1$ erasures. This guarantee is sharp.
At length $2m+2$ the lost part can distinguish the logical basis states
with nonzero advantage. The burst bound concerns a single interval.
It gives no such guarantee for the same number of scattered losses.

The construction takes the local indistinguishability idea from
[Li and Boyle, §§III–IV](https://arxiv.org/pdf/2311.13040) and uses the
[Knill–Laflamme conditions](https://arxiv.org/abs/quant-ph/9604034).
The proof below builds the recovery operation directly. All theorem names
are in `TDCSG.Physics.Code`. The Fibonacci extension at the end is
a separate paper argument.

## What the dynamics supplies

For the rotation $x\mapsto\{x+s\}$ with $s=(\sqrt5-1)/2$, record
$\lfloor x+s\rfloor$ before each step. The first six bits are

| Starting coordinate | Record | Weight |
| --- | --- | --- |
| $1/10$ | `010110` | 3 |
| $1/5$ | `011010` | 3 |

The entries follow by taking differences of $\lfloor x+ks\rfloor$
for $0\le k\le6$, using $0.618<s<0.619$. A zero sends the phase to at
least $s>1/2$, so a second consecutive zero is impossible. Yet both
records begin and end with zero. Closing the memory into a ring puts
these two zeros next to one another. The shift operation below permutes
**memory registers**. It need not produce another valid return record.
The dynamics supplies the two classical seeds. Preparing coherent
amplitudes, inflating blocks and doubling a period are coding operations.

## Why coherent averaging matters

A raw record split at the erasure has state $|e\rangle|r\rangle$,
with $e$ lost and $r$ retained. For two such states, tracing out $e$
multiplies their outer product on the surviving registers by
$\langle e'|e\rangle$. At a differing erased site this factor is zero.
The plus and minus superpositions therefore become identical after loss.
See `raw_coherence_zero` in [CodePatch](../../TDCSG/Physics/CodePatch.lean).

Instead, for two length-$n$ words $w_b$, prepare

$$
V|b\rangle=\frac1{\sqrt n}\sum_{i=0}^{n-1}|T^i w_b\rangle,
\qquad (T^i w_b)_j=w_b(i+j\bmod n).
$$

The [necklace hypotheses](../../TDCSG/Physics/CodeBasic.lean) require
all $2n$ shifted words to be distinct and the two weights to agree.
Both hold for the records above by `six_necklace`. Removing one bit
leaves its value determined by the common weight minus the surviving
weight. Thus the retained string still identifies the whole row $(b,i)$.
Over all shifts the number of ones at any fixed position equals the
weight, independently of $b$.

[Code](../../TDCSG/Physics/Code.lean) proves `Necklace.cyclic_orthonormal`
and `Necklace.correctable`. The identity `encode_eq_cyclic` ensures one
fixed encoder works for every erasure position. Write $V_e x$ for the
surviving amplitudes with the erased register fixed at $e$.
For these six-bit seeds, `six_knill_laflamme` gives

$$
\langle V_e x,V_d y\rangle=\tfrac12\delta_{ed}\langle x,y\rangle.
$$

The erased qubit has density $I/2$ on every unit input, and the reduced
cross term between distinct logical basis states vanishes.
The theorem `six_recover` restores every entry of $|x\rangle\langle y|$.

## A decoder for arbitrary finite patches

In [CodePatch](../../TDCSG/Physics/CodePatch.lean), the logical alphabet
$L$ and the nonempty sample set $I$ are finite. Each row $(b,i)$ has a lost
pattern $E(b,i)$ and retained pattern $R(b,i)$. The encoder assigns it
amplitude $x_b/\sqrt{|I|}$. The two hypotheses of `Patch.Correctable` are

1. $R$ is injective on all rows.
2. For every $e$, the number of $i$ with $E(b,i)=e$ is independent of $b$.

Fix a reference symbol $a$. Match samples separately in each fiber of
$E$ to get permutations $\sigma_b$ satisfying
$E(b,\sigma_b i)=E(a,i)$. The surviving basis can now be relabelled by

$$
U|R(b,\sigma_b i)\rangle=|b\rangle|i\rangle.
$$

Injectivity makes this an isometry on the span of the retained rows.
For every $e$, the new amplitudes are
$(UV_e x)_{b,i}=x_b A_{e,i}$ with
$A_{e,i}=\mathbf1_{E(a,i)=e}/\sqrt{|I|}$. This proves the factorization
for arbitrary complex inputs, including their relative phases.
Taking overlaps gives
$\langle V_e x,V_d y\rangle=\langle x,y\rangle\langle A_e,A_d\rangle$.
Summing the diagonal over $e$ returns $\langle x,y\rangle$.

After erasure the available matrix is
$\rho=\sum_e |V_e x\rangle\langle V_e y|$. Apply $U$ and trace out $i$.
The result at $(b,c)$ is
$x_b\overline{y_c}\sum_{e,i}|A_{e,i}|^2=x_b\overline{y_c}$.
This covers mixed states by linearity. The Lean statements are
`unpack_isometry`, `unpack_encode`, `knill_laflamme`, `encode_isometry`
and `recover` in `Patch.Correctable`. The decoder is specified on the
support reached by erasure. A channel on all inputs can additionally
send the orthogonal complement to a fixed state. That extension and
a gate implementation are outside the Lean result.

## A sharp growing burst bound

[CodeScale](../../TDCSG/Physics/CodeScale.lean) repeats each bit $m$
times, then duplicates the resulting period. For each logical symbol,
superpose the $6m$ shifts of one period with amplitude $1/\sqrt{6m}$.
Every physical position has a block index modulo 12 and a fine offset
in $\{0,\ldots,m-1\}$. The full interval from $(j,t)$ to $(j+2,t)$
contains $m-t$ sites, a whole block, and $t+1$ sites, hence $2m+1$
sites. `Scale.arc_card` and `Scale.arc_burst` cover all starts.
`Scale.Burst` allows any subset of this interval.

**Equal local counts.** Both cyclic seeds have exactly the triples
`001`, `010`, `011`, `100`, `101`, `110`, once each. Fix the fine shift.
A window of $2m+1$ sites meets at most three consecutive shifted blocks.
Matching their triples permutes the six coarse shifts and preserves
every bit in the window simultaneously. This gives `Scale.Burst.matching`.

**Unique complement.** The erased sites occupy at most three consecutive
physical blocks. For each block modulo six, at least one of its two
copies survives intact. Reading offset zero in these copies identifies
the seed and coarse shift. At any other offset we can tell whether
the shift carried into the next block, since consecutive rotations are
distinct. The list of carries determines the fine shift. This proves
`Scale.Burst.unique`. The resulting theorem `Scale.Burst.recover` uses
the same encoder at every position by `Scale.table_encode`.

**Failure one site later.** Erase the last bit of block zero, all of
blocks one and two, and the first bit of block three. Consider the
outcome $0\,1^m0^m\,1$. Its first two bits differ, forcing fine shift
zero. The coarse pattern must be `0101`, which occurs once in the
first seed and never in the second. [CodeLimit](../../TDCSG/Physics/CodeLimit.lean)
proves `Scale.longer_card` and the exact diagonal test
`Scale.longer_leaks`. The probabilities are $1/(6m)$ and zero. By
necessity of the Knill–Laflamme conditions this interval cannot be
corrected exactly.

## Unequal Fibonacci blocks, a paper extension

Use the inflation $1\mapsto10$, $0\mapsto1$ from
[Li and Boyle, §IV](https://arxiv.org/pdf/2311.13040#page=4).
After $k$ inflations the images of zero and one have lengths $A,B$
starting at $(1,1)$ and evolving by $(A,B)\mapsto(B,A+B)$.
The period has length $N=3(A+B)$ for both seeds. Double it and
superpose $N$ distinct phases. A burst of length $2A+1$ spans at most
three inflated letters since $A\le B$. Count its possible starts by
the original triple and offset within the first inflated letter.
Matching equal triples preserves the offset range and all observed bits,
so the multiplicities agree even for unequal block lengths.

For this particular substitution the parsing is unique on a cyclic
image. Pair every zero with its preceding one and read each unpaired
one as a singleton. A rotation preserving the image must preserve this
partition. It therefore induces a cyclic symmetry of the parent word.
Inductively the parents are primitive, so every block is fixed and the
rotation is trivial. Likewise an equivalence between the images would
descend to an equivalence of the seeds. The unbroken complement of
a burst contains a full period since $2A+1\le N$. It determines the
seed and phase. The two patch hypotheses therefore apply, giving a
guaranteed fraction $(2A+1)/(6(A+B))$ tending to
$1/(3(1+\varphi))$, where $\varphi=(1+\sqrt5)/2$.
This argument concerns finite rings. It makes no claim that the seeds
extend to infinite Fibonacci tilings or that the inflation is a disk move.

## Side question for approximate recovery

In the equal-block family, length $2m+1+a$ with $0\le a\le m$
meets four shifted blocks for $a$ of the $m$ fine alignments.
The complement still determines a full row. A possible extension is
to align triples on the other $m-a$ alignments and use arbitrary
permutations on the exceptional ones. Tracing out the alignment should
give a mixture of exact recovery and a channel of weight $a/m$,
suggesting a diamond norm error at most $2a/m$ even with an entangled
reference. A formal channel proof and matching lower bounds remain open here.
