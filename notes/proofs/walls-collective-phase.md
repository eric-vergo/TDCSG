# One known erasure with arbitrary collective site phases

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For $N=2t\ge4$ ordered binary registers, write $n=N-1$. At every pair
of distinct input sites $A,B\in\mathbb C$, the maximum logical dimension is

$$
K_{\max}=\binom{n}{t}=\frac12\binom{2t}{t}.
$$

This gives three states for four registers and ten for six.
[Sharp bound and recovery](../../TDCSG/Walls/CollectivePhase.lean)

## Channel and test

Erase one register and flag its position. The lost bit $b$ is inaccessible.
On all surviving registers use the same map

$$
|A\rangle\mapsto\alpha|g(A)\rangle,\qquad
|B\rangle\mapsto\beta|g(B)\rangle,
$$

where $g$ is any permutation of the plane and both phases are arbitrary
unit complex numbers. Site labels are exact and distinct sites are
orthogonal. A survivor string of weight $w$ picks up
$\alpha^{n-w}\beta^w$. The conditional Knill–Laflamme test compares
any two branches at the same loss position, allowing different lost
bits, permutations and phases on the two sides. The overlap matrix on
logical columns must be scalar for each such pair.
[Channel definitions](../../TDCSG/Walls/CollectivePhaseBasic.lean)

## Why one weight suffices for the upper bound

Take arbitrary orthonormal complex encoding columns. Fix the loss
position $i$ and write $v_{b,k}(x)$ for the amplitude of logical column
$k$ at survivor tuple $x$ with $b$ inserted at $i$. Use identity
permutations and unit phases except for a phase $z$ on the second
site on the right. The overlap is

$$
P_{kl}(z)=\sum_x \overline{v_{b,k}(x)}v_{d,l}(x) z^{|x|}.
$$

At every point of the unit circle the off-diagonal entries vanish and
the diagonal entries agree. Polynomial equality therefore holds
coefficient by coefficient, even for $b\ne d$. For $b=d$, any layer
containing a nonzero amplitude has a nonzero scalar Gram matrix. Its
$K$ restricted columns are independent in a space of dimension
$\binom nw$. At least one such layer exists for positive $K$, and the
largest layer has size $\binom nt$.
[Polynomial and rank proofs](../../TDCSG/Walls/CollectivePhaseBound.lean)

## Balanced pairs and coherent recovery

Use each weight-$t$ word starting with zero as a representative $u$.
Encode it as $(|u\rangle+|\bar u\rangle)/\sqrt2$. This works also
for odd $t$, when every such word has odd parity. Fixing the lost bit
selects just one word, and its surviving weight is $t-b$ independently
of the logical label.

The image of the erased symbol occurs $t-1$ times and the other image
occurs $t$ times. Both appear. Order the two labels by their counts to
obtain the syndrome. Read the less frequent label as zero and insert
zero at the lost position. Complement if needed to restore an initial
zero. This recovers the representative. Two reachable tuples coincide
exactly when both the representative and ordered syndrome coincide.
[Word and collision proofs](../../TDCSG/Walls/CollectivePhaseWords.lean)

Use this factorization coherently and trace out the syndrome. The
decoder needs only the flagged position for fixed $N$. In each branch
the common phase cancels, leaving half of every logical matrix unit,
including the off-diagonal ones. The two branches sum to the original
unit. Lean proves this identity on the reachable span for arbitrary
errors depending on the lost bit. Linearity gives preservation with
any finite-dimensional reference by applying the identity entrywise.
The formal statement concerns matrix units. One can extend recovery to
a trace-preserving channel on all inputs by sending the orthogonal
complement of the reachable span to a fixed output state.

The [phase-free disk theorem](walls-erasure-bound.md) has a different
error family. The balanced construction still works for any subgroup
of the present collective errors. Its optimality for actual spin lifts
does not follow unless enough relative phases are available jointly
with the required permutations. Independently chosen register errors
and unknown register order are outside this model.
