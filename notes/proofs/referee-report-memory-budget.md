# Independent review of common words under a block cap

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

The [finite bounds](physics-surplus-memory.md#what-changes-with-a-block-cap)
pass review. They limit the independent pools used in the upper-bound
argument. The optimal memory dimension at a prescribed cap remains open.

## Counting joint actions

[SpinMask.eval](../../TDCSG/Physics/SpinMaskWord.lean) acts with the
rightmost signed block first. On the plane, reducing powers modulo
the disk order, dropping zero powers and combining adjacent equal
centres gives an alternating spelling. This bounds the number of
permutations even when different probes activate different blocks.
The spin lift need not survive the reduction. Distinct assignments
differ on a probe in the plane, by injectivity of the target list.

At orders eight and radius 128 I used
[infinite_sites](../../TDCSG/Physics/SurplusMemorySpin.lean) to embed
seven probes and fourteen targets disjointly in the radius-$1/10$
patch of the zero class. [Pooled.joint and exists_pooled](../../TDCSG/Physics/MemoryBudget.lean)
then give a finite feasible cap and rule out two blocks, since
$1+14+98=113<128$. The one-probe estimate $529/25$ alone leaves
two targets possible. Three blocks give 799 spellings, which
does not establish feasibility.

Condition on every target except one name occurring only on the
left. Even three copies of it give a single random row choice.
I checked squared Frobenius mass $1/2$ for a binary pool.
The conditional matrix has rank one, so its trace norm is also
its Frobenius norm. The lower bound applies before averaging the
other names or erasing slots. A next test is to find smaller
families of assignments with the same suppression of off-diagonal
terms after averaging.

## Rank and the hidden route

[uniform_target](../../TDCSG/Physics/MemoryBudgetRank.lean) groups
the erased and reference indices on the same side. It keeps
reference coherences and divides the Gram matrix by the logical
dimension. The trace-one assertion concerns the full marginal.
The selected block uses the union of compatible survivor strings
over all selected rows and logical inputs. The scalar target of
mass $p$ is prescribed separately. For the three-string control I
obtained $\operatorname{diag}(1/3,1/3,0)$ at erased symbol zero.
Against $(2/9)I$ the zero eigenvalue contributes $2/9$ and the
other two contribute another $2/9$ together.

[reading_words](../../TDCSG/Physics/MemoryBudgetRoutes.lean)
realizes all four choices of experiment and route at some common
cap. With the fixed erased marker the two constant survivor words
are orthogonal whenever a slot survives. Packing them as two
symbols is a written identification. On these symbols
[Exact](../../TDCSG/Physics/RouteOverlap.lean) checks every matrix
unit. Any normalized mixture of the two matching routes gives
the identity. Exchanging names on one route gives an off-diagonal
overlap of one, so
`reading_bound` rules out a qubit for any finite family of encoder
branches with a nonzero branch, complete decoder and both amplitudes
nonzero. This test fixes the cut and the occupied two-symbol space.

## Verification

```sh
lake build TDCSG.Physics
lake env lean scripts/physics/MemoryBudget.lean
```

Both passed, as did direct checks of the three modules. A fresh
`import TDCSG.Physics` checked the embeddings, binary mass, exact
erased block, route realization and off-diagonal overlaps. At three
blocks I also checked 299 spellings at orders five and seven.
The public theorem checks used only `propext`, `Classical.choice`
and `Quot.sound` or fewer axioms.
