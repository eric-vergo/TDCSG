# Spin signs at the cost of a shared square swap

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At radius two with a left quarter-turn and a right half-turn, the same
word swaps ticks 2 and 3 at angles $-\pi/4$ and $3\pi/4$ in ten signed
blocks. This requirement forces the permutation $(0\ 1)(2\ 3)(4\ 5)$
of the four ticks and two bays. Relative to the reference word `ten`,
each of the **32 even subsets** of the six input sites can receive a
minus sign on its full two-dimensional complex spin fibre at that
same optimal cost. An odd subset is impossible at every length.
See [swaps_iff_run_ten and relativeSpin_optimal](../../TDCSG/Physics/SharedClockSpin.lean)
and the [positional cost proof](physics-shared-clock.md).

## Spin coordinates and the parity constraint

Write $a$ and $b$ for the left and right half-angle phases per
generator step, so $a^4=b^2=-1$. Scale the first column of the affine
frame at sites 0 through 5 by
$(1,a^3,a^2,a,b,ba^3)$ and its second column by the conjugate phases.
The affine frames are invertible. In these coordinates, the left
generator changes sign only at input 1, which closes its four-cycle.
The right generator changes sign at inputs 4 and 5, which close its
two two-cycles. Inactive sites have phase one. The matrix proof
extends to every signed exponent and acts on both spin coordinates.
See [eval_spinChart](../../TDCSG/Physics/SharedClockSpinBasic.lean).

The induced action on the twelve pairs of a site and a sign has
permutation sign equal to the sign of the underlying six-site
permutation. The positional permutation acts on both sign layers,
contributing a square, while each fibre reversal exchanges one pair.
One reversal gives the sign of the left four-cycle. Two give the sign
of the right double transposition. The identity extends by
multiplicativity to signed words. Comparing any two words with the
same six-site permutation therefore yields a unique even relative
mask, and each fibre comparison is exactly a sign on the whole
fibre. See [sign_spinRun](../../TDCSG/Physics/SharedClockSpinBasic.lean)
and [relativeSpin_existsUnique](../../TDCSG/Physics/SharedClockSpin.lean).

Even-signed permutations occur in the standard signed model of the
type-$D$ Coxeter group. Here the even constraint applies to the
relative action, which fixes the positions. The disk geometry and
the ten-block cost use the specific square and its bays.
[Santocanale, *Bijective proofs for Eulerian numbers of types B and D*](https://arxiv.org/abs/2104.12445)

## Five full-turn edits

The Lean word is in multiplication order, so the rightmost block
acts first. An extra full turn flips the current active spins and
fixes their positions. To find the affected input labels at an
edited block, follow the suffix to its right and apply the disk test.
For zero-based block indices $0,1,2,4,6$ the resulting supports are

| Index | Pulled-back support |
|---:|:---|
| 0 | $\{0,1,4,5\}$ |
| 1 | $\{2,3,4,5\}$ |
| 2 | $\{0,1,2,5\}$ |
| 4 | $\{0,2,4,5\}$ |
| 6 | $\{0,1,2,4\}$ |

Lean checks the lifted action for all 32 choices of edits and
that their symmetric differences cover the even masks. For example,
editing blocks 0, 2 and 4 gives $\{0,5\}$. A full turn changes the
integer exponent inside an existing signed block, so the word still
has ten blocks. The positional lower bound already forces ten.
See [tenSupport_basis, spinTen_relative and relativeSpin_optimal](../../TDCSG/Physics/SharedClockSpin.lean).

The shared phase request is a condition on positions. The signs
above are measured relative to `ten` at those positions. The cost
counts signed powers, so an exponent change can change the number
of individual generator turns at the same block count.

## Replay

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake build TDCSG.Physics.SharedClockSpin
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean scripts/physics/SharedClockSpin.lean
```
