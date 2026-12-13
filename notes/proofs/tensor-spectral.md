# Spectral points and the obstruction to averaging

Eric Vergo and OpenAI GPT-6.3 Astra

The [definition of a spectral point](../../TDCSG/Tensor/Spectral.lean)
follows [*Arithmetic tensor geometry*, §3](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L591-L636).
Fix the sites and field. A point assigns a nonnegative real number to
every coefficient tensor, with arbitrary finite bases at the sites.
It preserves zero and one, adds on direct sums, multiplies on grouped
tensor products and decreases under independent local linear maps.
Mutual restriction therefore forces equal values. This formulation
avoids choosing a representative of each equivalence class.

## Formal results

1. [Matrix normalization](../../TDCSG/Tensor/SpectralMatrix.lean).
   Choose coordinates on the image of a matrix of rank $r$. The matrix
   factors as a surjection followed by an injection. Splitting these
   two maps gives the reverse restriction to the identity of size $r$.
   Apply both directions to block sums and Kronecker products to prove
   their rank laws over every field.
2. [Site operations](../../TDCSG/Tensor/SpectralOperations.lean).
   After reindexing assignments, the grouped product flattens to a
   Kronecker product. In a direct sum each site independently chooses
   a block. On each side of a nontrivial cut, assignments with mixed
   choices give zero rows or columns. Deleting them leaves the usual
   block sum. The proof of `rank_supported` covers empty bases too.
3. [Cut points](../../TDCSG/Tensor/Spectral.lean). The rank across a
   fixed nontrivial cut obeys all five laws. A label of size $q>0$
   has value $q$ when it occurs on both sides and one otherwise.
   This gives `planarCalibration_bool` for every placement of two sites.
   In particular the price of a wire is its length times $\log_2 q$.
4. [Ordinary sums](../../TDCSG/Tensor/SpectralSum.lean). For any point
   $\varphi$, fold the two local blocks onto their common output space.
   The resulting restriction gives $\varphi(A+B)\le\varphi(A)+\varphi(B)$.
   Induction gives the finite sum rule. If each value is at most $B$
   and the sum has positive value, `SpectralPoint.log_sum_le` proves
   $a\log_2\varphi(\sum_j T_j)\le a\log_2 B+a\log_2 m$ for $m$
   summands and any scale $a\ge0$. The summands can have different
   rank profiles.

## A counterexample on a line

[LineFailure](../../TDCSG/Tensor/SpectralFailure.lean) is proved for
every field and integer $q>1$. At $0,1,2$ take one wire of size $q$
on the first segment and one on the second. Include them in disjoint
blocks of the same local spaces, obtaining $A$ and $B$. Their ordinary
sum is the direct sum. Each nontrivial threshold cut separates exactly
one wire, so the sum has rank $q+1$ on that cut. Its integrated log
rank agrees with a size $q+1$ label on all three sites. Thus

$$
 H_{\rm cut}(A)=H_{\rm cut}(B)=\log_2 q,\qquad
 H_{\rm cut}(A+B)=2\log_2(q+1)>\log_2 q+2.
$$

The strict inequality is $(q+1)^2>4q$. The span is two, so even the
weaker upper bound for ordinary sums fails. This calculation concerns
the proposed extension of the integrated rank formula to arbitrary
tensors. The shared-label evaluations themselves remain valid.

## What a planar argument still needs

For a placement $z$ of a finite set $P$ of at least two sites, the
Lean proposition `PlanarCalibration K z` asks for **one** spectral
point satisfying, simultaneously for every subset $S$ and $q>0$,

$$
 \Delta(z(P))\log_2\varphi(D_S(q))=\Delta(z(S))\log_2 q.
$$

Here $D_S(q)$ has one-dimensional factors away from $S$. The target
concerns one placement. A spectral space further requires compatibility
as placements vary. The [flat diagonal law](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean)
takes a spectral price system with joint convexity as input.
The [finite plane criterion](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/FinitePlaneCriterion.lean)
builds such a plane from a finite spectral point whose wire metric
violates the tree four-point condition. For a cut the sites collapse
to two classes. Among the three pairings of any four sites, the two
largest sums of paired distances always coincide. Thus this route
would require a different spectral point.

For the [many-site two-error problem](tensor-cuts.md#research-target-for-different-wire-profiles)
one also needs a lower bound on the value retained under the two
simultaneous errors. Ordinary restriction monotonicity only handles
exact linear maps. The [modular comparison in §5](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L912-L1064)
and the [transfer to shared indices in §8](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2000-L2110)
address that additional issue in the paper. The general planar existence
and transfer steps remain external here.
