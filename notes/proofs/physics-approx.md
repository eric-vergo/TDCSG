# Optimal recovery past the burst threshold

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

Take the [doubled six-block memory](physics-code.md) on $12m$ sites,
$m\ge1$. Erase a known cyclic interval of $2m+1+a$ sites, $0\le a\le m$.
The decoded channel is a random phase flip with probability $a/(3m)$.
Every diagonal entry survives. Every off-diagonal entry is multiplied by
$1-2a/(3m)$. This also holds blockwise for a logical qubit entangled with
a reference of any finite dimension.

The Lean proofs give the channel, the exact count of lost patterns that
fail to match, and optimality among sample permutations. The last section
derives optimality among all recovery channels on paper. Throughout,
the diamond norm has **no factor of one half**.

## A decoder for partial matches

[ApproxPatch](../../TDCSG/Physics/ApproxPatch.lean) uses the same
uniform encoder as [CodePatch](../../TDCSG/Physics/CodePatch.lean).
Suppose the retained string $R(b,i)$ identifies the whole row. Pick one
sample permutation $\sigma_b$ per bit $b$. Write
$e_b(i)=E(b,\sigma_b i)$ for the aligned erased string and $N$ for
the number of samples. On the reachable support the decoder sends
$|R(b,\sigma_b i)\rangle$ to $|b\rangle|i\rangle$, then discards $i$.
The basis relabelling is isometric by row uniqueness and bijectivity.
Off the support one can send the orthogonal complement to a fixed state.

After both traces the matrix unit $|b\rangle\langle c|$ retains the factor

$$
\frac1N\sum_i \mathbf1_{e_b(i)=e_c(i)}.
$$

Indeed tracing out the sample forces the two labels to coincide, and
tracing out the erased string forces the two patterns to coincide.
With $D=\#\{i:e_0(i)\ne e_1(i)\}/N$, this factor is one for $b=c$
and $1-D$ otherwise. The theorem `Patch.readout_erase` treats arbitrary
outer products. The definition `Patch.transmit` expands a joint input in
matrix units with reference indices untouched. Writing $Z=\mathrm{diag}(1,-1)$,
`Patch.random_flip` proves entry by entry that

$$
(\mathcal C\otimes\mathrm{id})(X)=(1-D/2)X+(D/2)(Z\otimes I)X(Z\otimes I).
$$

## Counting the misses

[ApproxScale](../../TDCSG/Physics/ApproxScale.lean) starts the arc at
block $j$, offset $t$. It takes the suffix of that block, the entire next
block, and the first $t+a+1$ sites of the following two blocks combined.
The block indices wrap modulo 12. Theorems `Scale.wide_card` and
`Scale.wide_unique` give the length and retained row uniqueness.
At most four consecutive physical blocks are touched. For each block
modulo six at least one copy survives, so at each offset we see a
complete cyclic seed. Offset zero identifies the bit and coarse shift.
The offsets where the shift advances by one block identify the fine shift.

For fine shift $r$, set $v=(r+t)\bmod m$. Label the coarse starts by
the initial triple of the shifted interval, using the first seed's
zero-based indices. Each triple occurs once per seed.

| Label | Triple | Fourth bit in 010110 | Fourth bit in 011010 |
| --- | --- | --- | --- |
| 0 | 010 | 1 | 0 |
| 1 | 101 | 1 | 0 |
| 2 | 011 | 0 | 0 |
| 3 | 110 | 0 | 1 |
| 4 | 100 | 1 | 1 |
| 5 | 001 | 0 | 1 |

The last site lies $2m+a$ positions past the first. A fourth shifted
block appears exactly when $v+a\ge m$. This happens for $a$ fine
shifts because translation modulo $m$ is bijective. Exactly four labels
then fail to match. These are `Scale.miss_iff` and `Scale.miss_count`.
Thus `Scale.wide_loss` gives $D=4a/(6m)$ and `Scale.wide_recover`
specializes the joint channel formula. The theorem `Scale.wide_one`
identifies the one-extra-site example in [CodeLimit](../../TDCSG/Physics/CodeLimit.lean).
Its correction is imperfect for every $m$, yet `Scale.wide_loss_tendsto`
gives vanishing loss for any fixed excess and any sequence of starts.

**Why no permutation can improve this.** The erased pattern itself
determines the aligned label. If fine shifts $r<s$ gave equal patterns,
look at offsets $m-s-1,m-s$ in each physical block. The shift $s$
crosses a boundary there and $r$ does not. Both offsets are visible in
the second block and in at least one adjacent block. Equality forces
three identical consecutive letters in the second row, impossible in
either seed. With equal fine shifts, sampling offset $t$ in the first
three blocks recovers the triple. This proves `Scale.lost_label`.
Consequently the rows at every missed label have no possible partners,
as formalized by `Patch.minimal_misses` and `Scale.wide_minimal`.

## Optimal diamond error, a paper argument

The exact channel formula gives
$\|\mathcal C-\mathrm{id}\|_\diamond\le D$ by the triangle inequality
and unitary invariance of the trace norm, uniformly over references.
Equality holds already on $|+\rangle$, since $Z|+\rangle=|-\rangle$
is orthogonal to it.

To bound every decoder, write $\mathcal E$ for encoding followed by
erasure and $P_\pm=|\pm\rangle\langle\pm|$. The difference $P_+-P_-$
consists of the two off-diagonal matrix units. By lost-label uniqueness,
$\mathcal E(P_+-P_-)$ is a direct sum over matched labels of the matrices
$\left(\begin{smallmatrix}0&1/N\\1/N&0\end{smallmatrix}\right)$
on the corresponding pairs of retained rows, and zero elsewhere.
Row uniqueness makes these pairs orthogonal. Its trace norm is therefore
$2(1-D)$. For any recovery channel $\mathcal R$ with diamond error
$\epsilon=\|\mathcal R\mathcal E-\mathrm{id}\|_\diamond$, trace-norm
contractivity on Hermitian differences and the triangle inequality give

$$
2=\|P_+-P_-\|_1\le 2\epsilon+
\|\mathcal R\mathcal E(P_+-P_-)\|_1\le 2\epsilon+2(1-D).
$$

Hence $\epsilon\ge D$. The minimum diamond error is exactly $2a/(3m)$.
The erased logical basis states also have trace distance $D$ with the
usual half-norm convention. They are diagonal by retained row uniqueness,
and their uniform distributions share exactly $N(1-D)$ outcomes.
These norm and optimality conclusions concern full intervals. For a known
subset, discarding the remaining sites of a covering interval gives the
same upper bound without implying a matching lower bound.
