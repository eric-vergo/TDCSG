# Three shortest words are necessary for all spin lifts

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A seven-site orbit answers the [single-word question](physics-lift-cost.md).
A three-cycle costs **seven signed blocks**. All 64 spin lifts attain
this minimum. Changing powers by full turns in one shortest word reaches
32 lifts, and two such families reach at most 48. Exactly three suffice.

## A test for one word

For each block, apply the suffix on its right to every input site and
record a binary column indicating membership in the block's closed disk.
A full revolution in that block negates precisely those inputs on their
full spin fibres. [LiftSpan.edited_iff](../../TDCSG/Physics/LiftSpanBasic.lean)
proves that allowing arbitrary signed multiples of the disk orders gives
exactly the binary span of these columns. The theorem allows arbitrary
input sites at positive radius and positive orders.

On a [strict hinge](physics-hinge-frames.md), two full cycles sharing
one site, a word spans every spin lift of its positional permutation iff
every binary coloring summing to zero on each column satisfies the
following condition. At two even orders it must be constant. If either
order is odd it must vanish. This is the dual of the even-mask or
all-mask test. See `coloring_iff`, `spans_iff_masks` and `spans_iff`.

## Two quarter-turns at radius two

Use [the disk action](https://arxiv.org/abs/2302.12950) with centres
$-1,1$. In order the sites are $0,-1-i,-2,-1+i,1+i,2,1-i$.
The generators are $A=(0\ 1\ 2\ 3)$ and $B=(0\ 4\ 5\ 6)$.
[Square.register and eval_position](../../TDCSG/Physics/LiftSpanSquare.lean)
verify the strict tests and the action at every signed exponent.

The target is $(0\ 5\ 6)$. Write the word in multiplication order,
rightmost block first. Modulo full turns its shortest solutions are

$$W_k=A^k B^{-1} A^{-k} B^{-1} A^k B^2 A^{-k},
\qquad k\in\{1,2,-1\}.$$

[shortest_iff and seven](../../TDCSG/Physics/LiftSpanPaths.lean)
prove exhaustiveness by reducing a shortest word to alternating nonzero
residues. The three displayed words agree even on the spin fibres.
After deleting idle blocks, input zero sees the effect of $B^{-2}$,
inputs five and six see $B$, and the remaining inputs see the identity.

Let $s_i$ be the sign bit at input $i$ relative to this common lift.
In addition to total even parity, each route imposes one equality.

| Route | Condition | Even mask requiring this route |
|---|---|---|
| $W_1$ | $s_2=s_3$ | $\{0,1\}$ |
| $W_2$ | $s_1=s_3$ | $\{0,2\}$ |
| $W_{-1}$ | $s_1=s_2$ | $\{0,3\}$ |

Two of three bits always agree. Any two equalities imply all three,
leaving 16 masks in the common intersection. See
[route_eq, route_iff, sizes, cover_iff, optimal and no_single](../../TDCSG/Physics/LiftSpanFamilies.lean).
The resulting three hyperplanes realize the binary case of
[Khare's subspace covering bound](https://arxiv.org/abs/0803.2746).
Lean proves the coverage and necessity directly.

Two controls on the same register separate the costs.

- $B A^2 B^2 A^{-1} B^{-1} A^2$ is a shortest word for its own
  permutation and spans all 64 lifts in six blocks. See `six` and
  `control_spans`.
- Counting individual signed quarter-turns, the three-cycle costs
  **eight**. Only $W_1$ and $W_{-1}$ fit, with $B^2$ spelled by
  two positive or two negative steps. The four words give just three
  masks, $\varnothing$, $\{1,4,5,6\}$ and $\{3,4,5,6\}$. See
  [eight, eight_iff and letter_iff](../../TDCSG/Physics/LiftSpan.lean).

The [script](../../scripts/physics/LiftSpan.lean) checks that $W_1$ permits
arbitrary signs on five sites if signs at zero and three are free.
Leaving two and three free fails. All seven positional targets remain
prescribed. A separate breadth-first experiment on all 5,040 permutations
finds 2,441 with one spanning shortest word and 32 more requiring
multiple words, twelve at seven blocks and twenty at eight. These
aggregate counts are computational. A next test is to classify which
other pairs of cycle lengths force a cover by several proper families.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.LiftSpan
lake env lean scripts/physics/LiftSpan.lean
```
