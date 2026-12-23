# Spectral tails of the erased-reference target

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let an isometric encoder send a $K$-dimensional logical register into
erased and survivor registers. Start with a maximally entangled logical
reference. A principal block that restricts the erased words retains
all $K$ reference indices. If one set of at most $s$ survivor words
covers every selected erased word and every logical input, the block
$D$ has rank at most $s$. Separate bounds for each row do not suffice.
The full marginal has trace one. A block carries its actual mass before
conditioning. [Erased marginal and block bounds](../../TDCSG/Physics/MemoryTailErasure.lean)

For a positive semidefinite target $T$, put
$\tau=\sum_{j>s}\lambda_j(T)$, with eigenvalues in decreasing order
and repeated by multiplicity, and
$\Delta=\operatorname{tr}D-\operatorname{tr}T$. Then the unhalved trace norm satisfies

$$
\|D-T\|_1\ \ge\ \max\bigl\{|\Delta|,\ 2\tau+\Delta\bigr\}\ \ge\ \tau.
$$

When the traces agree the lower bound is $2\tau$, including for
subnormalized blocks of equal mass. The kernel of $D$ captures at least
$\tau$ of the target. This follows by expressing the support projector
of $D$ in an eigenbasis of $T$. Its diagonal weights are between zero
and one and sum to at most $s$. Applying the kernel projector to
$D-T$ therefore bounds its negative eigenvalue mass from below. The
formula follows by expressing the trace norm as the trace plus twice that
negative mass. For a positive rank budget, the bound is attained at any
prescribed nonnegative trace on a nonempty index type. Keep the leading
eigenspace of $T$, scale the retained eigenvalues down if their mass
exceeds the prescribed trace, or add the excess trace to one of them.
[Spectral bound and equality](../../TDCSG/Physics/MemoryTail.lean)

For a uniform target $uI$ the tail is $(\dim D-s)_+u$, and the trace
norm of the difference is the sum of the absolute eigenvalue shifts.
This recovers the uniform test and doubles its lower bound at equal
trace. The same result applies to a product target
$\sigma_E\otimes I_K/K$, including an erased state with off-diagonal
entries. [Uniform target](../../TDCSG/Physics/MemoryBudgetRank.lean)

The finite check uses two erased levels, a logical qubit and two
survivor labels. The erased state of the target is
$\left(\begin{smallmatrix}43/100&6/25\\6/25&57/100\end{smallmatrix}\right)$.
Its product target has eigenvalues $3/8,3/8,1/8,1/8$. The rank-two
tail is $1/4$, and an isometry with erased vector $(3/5,4/5)$ and
the logical state in the survivor register attains trace norm $1/2$.
A rank-two comparison of trace $3/4$ attains the single tail $1/4$
against that same target. [Finite checks and axiom audit](../../scripts/physics/MemoryTail.lean)

For the normalized approximation problem see [Ezzell, Holmes and
Coles](https://arxiv.org/abs/2203.00811) and [Johnston and Li](https://arxiv.org/abs/2510.08463).
The argument here also compares unequal masses before conditioning.

A low-rank erased target can make the cutwise tail vanish. The next
test is whether targets with sufficiently concentrated spectra can be
realized across both cuts of one encoder, with a decoder preserving
matrix units between distinct survivor alphabets. In reflected
cross-cell loss, the environment also keeps the route. Applying this
bound there requires an isometric representation with the route in the
erased degrees of freedom and compatible pooled survivor labels.
[Surplus-memory channel](physics-surplus-memory.md) · [Cross-cell loss](physics-cross-cell.md)
