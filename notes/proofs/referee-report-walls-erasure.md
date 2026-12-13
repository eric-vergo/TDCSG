# Referee report on binary registers with one known erasure

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Conclusion.** The [dimension theorem](../walls.md#24-one-erased-register-and-a-common-disk-word)
holds for every even $N\ge4$. For fixed distinct sites it gives $2^{N-2}$
logical dimensions if the pair forms a block, $2^{N-2}-1$ otherwise.
With free placement in the closed disk union the loss starts at the
necklace radius $S$, including equality. I found no defect in the
classification or the recovery identities.

## Model and recovery

1. **A physical branch.** The encoding is an isometry into the binary
   tuple space. For a known erasure position $i$, contract that slot with
   $\langle b|$ and apply the same permutation $g$ to all surviving point
   labels. The resulting operator on logical inputs is $E_{b,g}$. Its two
   branches for arbitrary choices $g_b$ obey
   $\sum_b E_{b,g_b}^*E_{b,g_b}=I$ because the permutations are injective
   and the slices partition the input coordinates. The Kronecker test
   for equality of the two output tuples gives exactly the overlap in
   [ErasureCodeBasic](../../TDCSG/Walls/ErasureCodeBasic.lean).
   The distinction $A\ne B$ matters. The fixed-site dimension theorem
   requires it and the free-placement definition includes it.
2. **Necessity of every cross term.** If one recovery works for every
   choice of words, it works for the mixture of any two such channels.
   Restrict to the finite span of their outputs. For each recovery
   operator $R_a$ and branch $E$ of the mixture, $R_aE$ sends every
   vector to its own line, since the recovered pure state is a sum of
   positive rank-at-most-one terms on that line. Linearity makes
   $R_aE$ scalar. Then $E^*F=\sum_a(R_aE)^*(R_aF)$ is scalar for any two
   branches, including branches with different lost bits and different
   words. Mixture weights can be divided out. Conversely the scalar
   overlaps give identical Gram matrices of the branch vectors for
   each logical label, with orthogonal spans across labels. Mapping
   these vectors to the logical label tensored with the corresponding
   branch vector at a fixed label preserves the Gram matrix, hence
   defines an isometry on their span and extends to its closure.
   Tracing out the second factor recovers the logical input. This
   channel interpretation is a mathematical check. Lean imposes the
   overlap equations directly and proves decoding for the exhibited
   codes.
3. **No measurement of the logical label.** The [word](../../TDCSG/Walls/ErasureCodeWords.lean)
   and [amplitude](../../TDCSG/Walls/ErasureCode.lean) proofs select one
   of two complementary even words in each branch with amplitude
   $1/\sqrt2$. The label occurring an odd number of times in the survivor
   is the image of the erased bit. The other occurs an even number of
   times, possibly zero only for the constant pair. For that pair a
   block is enough to determine the missing label. With both labels
   present no block hypothesis is needed. This proves joint injectivity
   in logical label and ordered syndrome, so the change of basis is
   coherent. The syndrome depends only on the error branch.
   [Syndromes](../../TDCSG/Walls/ErasureCodeSyndrome.lean)
4. **Scope of the recovery statement.** The type of a recovery in
   [ErasureCodeRecovery](../../TDCSG/Walls/ErasureCodeRecovery.lean)
   is an array of coefficients. Its type alone imposes no positivity
   or trace condition. The actual witness in the proof inverts an
   injective map on its image and takes the partial trace over the
   syndrome. In the first-slot-conjugated convention $k,l$ denotes
   $|l\rangle\langle k|$. Each branch contributes half this matrix unit.
   The decoder is chosen before both conditional permutations. On the
   reachable subspace it preserves trace and is completely positive.
   It gives zero on tuples outside its chosen image. For $K>0$ extend
   to a trace-preserving channel on all inputs by adding
   $\operatorname{tr}((I-P)\rho)|0\rangle\langle0|$, where $P$ projects
   onto the image span. This extension is outside the Lean identities.
   The dimension sets also contain zero by empty indexing.

## Upper bounds and geometry

1. The [rank argument](../../TDCSG/Walls/ErasureBoundRank.lean) needs
   full branch rank at only one position. A dependence yields a nonzero
   coefficient pair at some column. The common Gram matrix makes the
   corresponding combination vanish at every column. A nonzero
   coefficient allows elimination even when the other coefficient is
   zero. Dependence everywhere would make all rows proportional and
   contradict two orthonormal columns. Thus $2K\le2^{N-1}$ for $K\ge2$.
2. [Singleton intersection](../../TDCSG/Walls/ErasureBoundCollision.lean)
   allows a match of opposite bits. For each pair of lost bits the
   outer product on the two matching constant survivor coordinates
   vanishes, since it is scalar of rank at most one. A single nonzero
   coefficient on the first side therefore forces the entire other
   coordinate to vanish for every column and lost bit. This removes
   at least one coordinate at the independent position. Integrality
   yields $K\le2^{N-2}-1$ even if the same bit is matched on both sides.
3. [Directed separation](../../TDCSG/Walls/FoldStabilizer.lean) uses
   one-way inclusion of stabilizers. This inclusion survives conjugation.
   A turn moving the first point moves the second. For a valid turn
   centred at the first point the second may move alone, preserving
   their distance. Density near a punctured centre bounds this distance
   by $r$. All valid words on the first point now transfer to the second.
   Dense translations with valid representatives imply containment of
   the translated closed union in itself, forcing zero displacement by
   compactness. This works on the boundaries and at $S$. Comparing
   separately with each directed witness excludes both constant tuples
   and [forces weight two](../../TDCSG/Walls/ErasureBoundWeight.lean)
   on four registers for $K\ge2$.
4. [Block placement](../../TDCSG/Walls/ErasureBound.lean) uses two
   points of the common syndrome segment below $S$ at positive radius
   and the fixed centres at zero. [Sharpness](../../TDCSG/Walls/ErasureBoundSharp.lean)
   follows by retaining arbitrary numbers of columns of the full or
   reduced complement family. The first parameter of each dimension set
   counts the $N-2$ free bits. Odd lengths have upper bounds here.
   The [bound guide](walls-erasure-bound.md) labels its five-register
   discussion as prospective.

The errors relabel sites without extra phases. In particular the parity
argument determines the parity of each multiplicity. Its exact value can vary.
For six registers and the first bit erased as zero, representatives
$000011$ and $001111$ have respectively two and four surviving ones.
An extra factor $\mathrm i$ per one would give opposite phases. The
theorems do not claim correction for that enlarged error set. They
also leave arbitrary superpositions in one physical site register open.
The [construction guide](walls-erasure-code.md) distinguishes classical
residual information from coherent logical information. Its proposed
plane applications are outside this replay.

## Independent checks

As a separate exact calculation I enumerated all even words with first
bit zero. For the reduced family I tried all 12 ordered images of two
distinct sites among four labels. For the full family I used both orders
of each of two disjoint pairs. At each position I checked the physical
tuple equality test against simultaneous equality of logical word and
ordered syndrome for every pair of branches. I also decoded each tuple
by odd multiplicity, insertion and complementation. For every choice of
the two conditional images and each logical matrix unit, the sum of
the two decoded terms was twice that unit before applying the common
factor $1/2$.

| Registers | Dimension | Overlap comparisons | Recovered matrix units |
| ---: | ---: | ---: | ---: |
| 4 | 3 | 20,736 | 5,184 |
| 4 | 4 | 4,096 | 1,024 |
| 6 | 15 | 777,600 | 194,400 |
| 6 | 16 | 98,304 | 24,576 |
| 8 | 63 | 18,289,152 | 4,572,288 |
| 8 | 64 | 2,097,152 | 524,288 |

As a negative control the full family at each length fails with ordered
images $(0,1)$ and $(2,0)$ and erased bits zero and one. Only the
constant pair has a nonzero diagonal overlap.

Twenty fresh Lean examples using only the public `import TDCSG` checked the
maxima at zero, two and $S$, membership and exclusion up to eight
registers, the fixed-pair block equivalence, the five-register upper
bound, both directed witnesses, absence of both monochromatic survivor
tuples, forced weight two, explicit qutrit bits and normalized words,
disk correction and off-diagonal recovery for the qutrit and both
six-register codes. [Qutrit](../../TDCSG/Walls/ErasureCodeQutrit.lean)

## Kernel verification

The [public umbrella](../../TDCSG/Walls.lean) imports the two bound
endpoints and the explicit qutrit. Lean 4.36.0 built all 9,410 jobs.
The only warnings were eight unused tactics in CriticalRadius/Eight
and twelve in CriticalRadius/Twelve. The full project test suite was
last run at the earlier revision 2bd0547.

| Modules | Theorems | Definitions |
| --- | ---: | ---: |
| ErasureCodeBasic, ErasureCodeWords | 27 | 12 |
| ErasureCode, ErasureCodeSyndrome | 20 | 7 |
| ErasureCodeRecovery, ErasureCodeQutrit | 11 | 6 |
| ErasureBoundRank, ErasureBoundCollision | 11 | 0 |
| ErasureBound, ErasureBoundWeight, ErasureBoundSharp | 13 | 2 |
| FoldStabilizer | 4 | 0 |
| Total | 86 | 27 |

All 113 public roots matched the printed axiom inventory and their
declaration kinds in the leanexport 3.1.0 stream. Its closure contained
24,311 distinct theorem names, 7,590 definitions, 801 inductive types,
893 constructors and 803 recursors. Both checks found exactly
`propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the stream in the empty default
kernel environment.

## Reproducing the replay

Use the [wall recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.ErasureBound, `TDCSG.Walls.ErasureBoundCollision,
    `TDCSG.Walls.ErasureBoundRank, `TDCSG.Walls.ErasureBoundSharp,
    `TDCSG.Walls.ErasureBoundWeight, `TDCSG.Walls.ErasureCode,
    `TDCSG.Walls.ErasureCodeBasic, `TDCSG.Walls.ErasureCodeQutrit,
    `TDCSG.Walls.ErasureCodeRecovery, `TDCSG.Walls.ErasureCodeSyndrome,
    `TDCSG.Walls.ErasureCodeWords, `TDCSG.Walls.FoldStabilizer].contains m
```
