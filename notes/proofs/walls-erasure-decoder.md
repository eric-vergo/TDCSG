# Sharp fidelity for an isometric decoder after one known erasure

Eric Vergo and OpenAI GPT-6.3 Astra

Let $N\ge1$ be finite. The logical Hilbert space is $\ell^2(\mathbb N)$.
An encoder $V$ is a linear isometry into $\ell^2(A^N)$ for a discrete
physical alphabet $A$. For each erased position $i$, choose a linear
isometry $D_i$ on the surviving registers. Its output consists of a
logical register with an additional failure flag and an arbitrary
ancillary Hilbert space.

For the [finite references](walls-infinite-erasure.md) used here,
the optimal worst entanglement fidelity equals $1-1/N$. The worst case
ranges over erased positions and probability weights $p$ of finite
support in the specified logical basis. Each reference is the pure state

$$
\sum_j \sqrt{p_j}\,|j\rangle_{\rm ref}|j\rangle_{\rm logical}.
$$

The [upper bound](../../TDCSG/Walls/ErasureDecoderBound.lean)
`Decoder.worst_projected_le` holds for every such $V$ and family $D$,
including any physical alphabet admitting the encoder. The
[matching example](../../TDCSG/Walls/SingleExcitation.lean)
`SingleExcitation.projected_eq` uses a countably infinite alphabet.
It attains equality separately for every $i$ and every reference in
this class. The upper bound takes an infimum and does not require a
minimizing reference.

## What the decoder sees

Write $e_j=V|j\rangle$. For each possible lost label $a$, restricting
$e_j$ to tuples with $x_i=a$ gives a vector on the survivors. The
[decoder](../../TDCSG/Walls/ErasureDecoder.lean) applies $D_i$ to each of
these slices. The same $D_i$ must work for every $a$. Keeping $a$ as an
inaccessible environment coordinate models loss coherently and preserves
the norm of the complete state.

Let $v_{ij}(a)$ be the ancillary component at the correct output $j$.
Taking one coordinate cannot increase the norm. Thus
`Decoder.fiberBound` gives

$$
\|v_{ij}(a)\|^2 \le \sum_{x:x_i=a}|e_j(x)|^2.
$$

The [reference calculation](../../TDCSG/Walls/ErasureDecoderState.lean)
constructs the normalized decoded state. Taking its inner product with
the ideal entangled state tensored with an arbitrary environment vector
$\eta$ gives $\langle\eta,\sum_j p_jv_{ij}\rangle$. The residual after
subtracting this ideal component is orthogonal to every such target.
Consequently the probability of the ideal projection is

$$
F_i(p)=\left\|\sum_j p_jv_{ij}\right\|^2.
$$

This gives the operational interpretation of the expression in the
[general bound](../../TDCSG/Walls/InfiniteErasure.lean).
In particular, $\sum_i\inf_p F_i(p)\le N-1$.

## One excitation

Use a vacuum label and one distinct label for every logical $j$.
Encode $|j\rangle$ as the uniform superposition over the $N$ tuples
with label $j$ at one position and vacuum elsewhere. These columns
are orthonormal and extend to an isometry on all of $\ell^2(\mathbb N)$.

On a surviving tuple with exactly one excitation the decoder returns
its label and stores its location in the ancilla. Otherwise it signals
failure and stores the entire survivor tuple using a separate tag.
This assignment is injective even off the encoded subspace, so it
extends to an isometry of the whole survivor space.

When the lost label is vacuum, the output is the correct $j$ and the
ancillary vector is $N^{-1/2}\sum_{k\ne i}|k\rangle$, independent of
$j$. When the lost label is the excitation, only the failure flag
appears. The two branches have squared norms $1-1/N$ and $1/N$.
The success amplitude is common to every logical input, preserving
coherence. This gives the asserted fidelity for every finite reference.
For $N=1$ there are no survivors and success probability is zero.

The formulas in Lean describe explicit isometries and the stated
pure reference test. They do not quantify over general density
operators, arbitrary changes of the logical basis in the reference,
or infinite Schmidt support.

## A normalization distinction

On [page 4 of Hayden, Nezami, Popescu and Salton, arXiv:1709.04471v1](https://arxiv.org/pdf/1709.04471v1#page=4),
the displayed $U(1)$ expression sums over all integer $y$ for each
fixed input label $x$. The first output label is $-3y$, so those
terms are mutually orthogonal. With the displayed unit coefficients,
the squared norm of a finite partial sum is its number of terms.
That column therefore has no finite Hilbert norm as written. The
isometric-encoder hypothesis here requires unit columns. This observation
concerns only that display and makes no claim about other versions,
regularizations or constructions.
