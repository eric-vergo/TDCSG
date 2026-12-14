# Referee report on known-erasure fidelity in infinite dimension

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed the analytic and operational results from `0e9c7bf` through
`9bf800d`. For $N\ge1$ registers, the optimal worst entanglement fidelity
for one known erasure is $1-1/N$ in the stated isometric model. The
upper bound uses a countably infinite logical basis, an arbitrary physical
label type, and any fixed isometric decoder for each known loss position.
The infimum in Lean ranges over finite probability weights in the chosen
logical basis. The explicit code achieves the bound for every such reference
and every erased position using a countably infinite physical alphabet.
[Article](../walls.md#31-sharp-fidelity-for-one-known-erasure-in-infinite-dimension) ·
[Analytic proof guide](walls-infinite-erasure.md) ·
[Decoder proof guide](walls-erasure-decoder.md)

## Physical model and the reference test

1. The encoder $V$ is a complex linear isometry from $\ell^2(\mathbb N)$
   into $\ell^2(A^N)$. The encoded vectors $e_j=V|j\rangle$ are
   orthonormal. For loss of position $i$, fixing the lost label $a$
   identifies the corresponding fibre of physical tuples with the space
   of survivor tuples. This partitions the squared norm of the input
   into the squared norms of the conditional slices. The decoder $D_i$
   acts by the same isometry on every slice and the lost label is retained
   as an environment coordinate. Thus it has access to $i$ and the
   surviving tuple. The coherent output is still normalized. It contains
   the logical label, with a separate failure flag, and a Hilbert ancillary
   factor. Projection onto output label $j$ is a coordinate contraction.
   In a single fibre this yields the bound
   $\|v_{ij}(a)\|^2\le\sum_{x_i=a}|e_j(x)|^2$ used by the analytic theorem.
   [Decoder and fibre bound](../../TDCSG/Walls/ErasureDecoder.lean)
2. The reference data give the squared Schmidt coefficients $p_j$ of
   $\sum_j\sqrt{p_j}|j\rangle|j\rangle$ on the finite indicated support.
   Values of the weight function outside that support play no role.
   Both the coherent decoded vector and the target vector use
   $\sqrt{p_j}$. The reference label contracts matching terms and
   multiplies the two coefficients, leaving $p_j$. The map from
   environment vectors to ideal joint states is an isometry. The
   residual after subtracting the ideal state with environment vector
   $\sum_jp_jv_{ij}$ is orthogonal to its range. This identifies the
   squared norm with the probability of the ideal reference and logical
   projection independently of the formula used to define fidelity.
   [Reference state and projection](../../TDCSG/Walls/ErasureDecoderState.lean)
3. A worst case taken over a larger family of reference states is bounded
   above by the same number, because it includes the tested family.
   The matching theorem in Lean is stated for finite support in the fixed
   basis. The basis-vector formula for the successful branch preserves
   superpositions by linearity and continuity. The formal statement uses
   the pure reference projection described above.
   [Operational theorem](../../TDCSG/Walls/ErasureDecoderBound.lean) ·
   [Exact branch formula](../../TDCSG/Walls/SingleExcitation.lean)

## Upper bound and saturation

1. For a finite set $F$ of erased labels, sum the fibre bound over
   $a\in F$ and the $N$ positions. Each physical tuple outside $F^N$
   contributes to at most $N-1$ positions. A tuple in $F^N$ contributes
   exactly $N$. Since each encoded column has total mass one, the result
   is a bound of $N-1+\sum_{x\in F^N}|e_j(x)|^2$. The final sum is at
   most one for each $j$ and tends to zero on the logical basis by
   Bessel's inequality and finiteness of $F^N$. Thus the squared norms
   of the full environment stacks are uniformly bounded by $N$.
   [Finite box and stack estimates](../../TDCSG/Walls/InfiniteErasure.lean)
2. Regard the stack Hilbert space as real, so its inner product is the
   real part of the complex one. Projection of zero onto the nonempty
   closed convex hull gives $w$ with $\|w\|^2\le\langle w,V_j\rangle_{\mathbb R}$
   for every stack $V_j$. Let $u_F$ be the coordinate truncation of $w$.
   The inequality $2\langle u_F,V_j\rangle_{\mathbb R}\le\|w\|^2+
   N-1+\sum_{x\in F^N}|e_j(x)|^2$ follows from the fibre estimate and the
   elementary bound on twice an inner product. Cauchy–Schwarz bounds the
   omitted term by $2\sqrt N\|w-u_F\|$. First send $j$ to infinity on the
   fixed box, then take the limit over finite sets of labels ordered by
   inclusion. Square summability gives convergence, even when the label
   type is uncountable. The result is $\|w\|^2\le N-1$.
   [Minimal-norm argument](../../TDCSG/Walls/InfiniteErasure.lean)
3. A finite convex combination arbitrarily close to the bound supplies
   one reference for all loss positions at once. Every individual infimum
   is at most its fidelity for that reference. Thus their sum is at most
   $N-1$, and some fixed erased position has infimum at most
   $(N-1)/N=1-1/N$. The infimum need not be achieved by a finite reference.
   At $N=1$ the upper bound is zero. For $N>0$ it excludes fidelity one
   simultaneously for all positions and references.
   [Sharp upper bound on the worst position](../../TDCSG/Walls/ErasureDecoderBound.lean)
4. In the construction the tuple with exactly one excitation encodes
   its position and logical label injectively. The $N$ possible positions
   are orthogonal and the common amplitude has squared norm $1/N$.
   The encoded columns extend to an isometry of the entire logical
   Hilbert space. For survivor tuples with one excitation the decoder
   stores the position in its ancilla and returns the logical label.
   For every other tuple it returns the failure flag and uses a disjoint
   family of ancillary tags to store the tuple. This assignment is
   injective on the entire survivor basis, which gives a full isometry
   even on inputs away from the encoded subspace.
   [Encoder and total decoder](../../TDCSG/Walls/SingleExcitation.lean)
5. The successful branch has erased vacuum and a vector of $N-1$
   orthogonal position tags times the common amplitude. Its squared norm
   is $1-1/N$ and it is independent of $j$. The lost-excitation branch
   gives the failure flag with squared norm $1/N$. For $N=1$ the survivor
   space has only the vacuum tuple and the success sum is empty. The
   reference test always yields the squared norm of the common success
   vector because its weights sum to one. This establishes equality for
   every tested reference and every loss position with a single encoder
   and the fixed family of decoders.
   [Exact projection and worst-case equality](../../TDCSG/Walls/SingleExcitation.lean)

## Normalization context

The same unweighted $U(1)$ encoding formula appears in the version-one
main text of Hayden, Nezami, Popescu and Salton and in its Appendix A.
For a fixed input label, the first output label is $-3y$ as $y$ ranges
through the integers, so the displayed terms are distinct orthonormal
basis vectors with unit coefficient. The squared norm of any finite
partial sum is its number of terms. This particular displayed column
therefore lies outside the normalized Hilbert-space hypothesis of the
bound above. The observation concerns that version and display.
[Main text, page 4](https://arxiv.org/pdf/1709.04471v1#page=4) ·
[Appendix A, page 7](https://arxiv.org/pdf/1709.04471v1#page=7)

## Public verification

The [Walls umbrella](../../TDCSG/Walls.lean) exposes all six modules through
`import TDCSG`. Lean 4.36.0 completed all 9,534 jobs in
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`. The reviewed
modules built with no lint warnings after the small simplifier proof
edit in `SingleExcitation.spot_eq_iff`. The build replayed eight existing
unused-tactic warnings in `CriticalRadius/Eight` and twelve in
`CriticalRadius/Twelve`. The engine and animation suite was last run
for the order-seven integration. [Engine baseline](referee-report-supercritical-seven.md#public-verification)

Thirty-one fresh examples with only `import TDCSG` checked exact fidelities
and infima for $N=1,2,3,4$, upper bounds for arbitrary label and ancillary
spaces, the common-reference total and the sum of individual infima.
The tests use a singleton reference and an unequal two-label reference,
check state normalization, projection orthogonality and the slice
isometry, and distinguish the vacuum, successful and invalid-tuple
readouts. The successful environment is independent of the logical
label. The two physically distinct branches have the exact expected
output states and probabilities.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| ErasureDecoder | 11 | 8 | 0 | 0 | 0 |
| ErasureDecoderBound | 5 | 1 | 0 | 0 | 0 |
| ErasureDecoderState | 18 | 5 | 0 | 0 | 0 |
| InfiniteErasure | 4 | 0 | 0 | 0 | 0 |
| InfiniteErasureBasic | 5 | 10 | 1 | 1 | 1 |
| SingleExcitation | 36 | 13 | 0 | 0 | 0 |
| Total | 79 | 37 | 1 | 1 | 1 |

The inventory includes public declarations generated by Lean as well as
explicitly written ones. All 119 roots matched `#print axioms` entries
and declarations of the expected kind in the leanexport 3.1.0 stream.
The dependency closure contained 15,466 distinct theorem names, 5,205
definitions, 663 inductive types, 738 constructors and 665 recursors.
Both inventories reported only `propext`, `Classical.choice` and
`Quot.sound`. The empty default kernel accepted the stream through
`leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and its [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.ErasureDecoder, `TDCSG.Walls.ErasureDecoderBound,
    `TDCSG.Walls.ErasureDecoderState, `TDCSG.Walls.InfiniteErasure,
    `TDCSG.Walls.InfiniteErasureBasic, `TDCSG.Walls.SingleExcitation].contains m
```
