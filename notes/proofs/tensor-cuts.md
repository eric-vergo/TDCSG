# Cut ranks of finite continuation samples

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol

The formal results below concern matrix ranks, their integrals and
restriction costs. The distinction between a cut integral and a spectral
functional matters even for three sites. The example at the end explains why.

## Statements

For a finite set of occurrences $F$, a map $p:F\to I$ and nonempty
finite alphabets $D_i$, the coefficient of $a\in\prod_x D_{p(x)}$
is one if it factors through $p$, zero otherwise. At a cut $U$ of $F$,
the matrix rank is
$\prod_{i\in p(U)\cap p(F\setminus U)}|D_i|$.
Both empty sides and indices with empty fibre are allowed. If $p$ labels
orbits, equality of labels means reachability in the ambient system.

At positions $z_x$ in the plane, use the cut $\Re(e^{-it}z_x)>h$.
Half the integral over $0\le t\le\pi$ and real $h$ of the binary log
rank is $\sum_i \Delta(\{z_x:p(x)=i\})\log_2 |D_i|$, where
$\Delta$ integrates half the projected span. For a pair this gives the
Euclidean distance per common bit. Consequently a strict bit detects
precisely the radii above the endpoint threshold for distinct points.
At a finite threshold a closed bit detects attainment.

For an affine translate of a finite abelian group code $C$, the cut
rank times $|C|$ equals the product of the cardinalities of the two
projections of $C$. Consistent arrow phase equations are an instance.

## Proof map

1. [Shared](../../TDCSG/Tensor/Shared.lean) reads out separate assignments
   to internal and crossing indices. The induced row and column maps are
   injective. [Blocks.rank](../../TDCSG/Tensor/SharedBlocks.lean) factors
   the matrix through the crossing assignments and exhibits an identity
   minor of the matching size. The argument works over any field.
2. [Cut](../../TDCSG/Tensor/Cut.lean) identifies the separating thresholds
   with a half-open interval from the least projection to the greatest.
   This also handles ties. Each interval contributes its length times
   the binary log alphabet size. [CutWidth](../../TDCSG/Tensor/CutWidth.lean)
   integrates the absolute projection of a segment.
3. [Orbit](../../TDCSG/Tensor/Orbit.lean) starts with the coefficient
   test on all related pairs and identifies it with a shared tensor
   using the quotient map. [OrbitDisk](../../TDCSG/Tensor/OrbitDisk.lean)
   applies this to strict, closed and analytic hull reachability.
   At the fivefold exit, the strict value is zero, and the other two
   values are $2S\sin(\pi/5)$. [OrbitWeight](../../TDCSG/Tensor/OrbitWeight.lean)
   identifies the supremum over finite sample measurements with the
   supremum of their geometric widths. As in Lean's real supremum, use
   this statement for bounded orbits when interpreting the value.
4. [Code](../../TDCSG/Tensor/Code.lean) quotients the code by the sum
   of the projection kernels. Choose a representative per state, then
   vary the two kernel offsets independently. The resulting rectangles
   are disjoint on each side, so the same rank proof applies.
   [Phase](../../TDCSG/Tensor/Phase.lean) removes a particular solution
   by subtraction and uses the equivalence closure of the undirected
   edges. [PhaseTaylor](../../TDCSG/Tensor/PhaseTaylor.lean) proves the
   gain equation directly on Taylor coefficients. A slope of $\zeta^k$
   gives $a_j+k=a_i$ because transport uses the inverse motion. The
   corner loop forces a nonzero gain at its own source, giving the
   zero tensor. The phase labels in the tensor are independent formal
   coordinates. The corresponding degree-one germs span one dimension.
   The real logarithm in Lean has value zero at zero, so the real-valued
   cut integral is only interpreted on nonzero tensors.
5. [SharedRestriction](../../TDCSG/Tensor/SharedRestriction.lean) expands
   each site's linear map in coordinates. Multiplying the site matrices
   on each side gives a left and a right matrix factor on the flattening.
   Integrating rank monotonicity proves the weighted wire lower bound
   for an exact restriction.

## Uniform cut profile

Let $Y$ be a real shared tensor and $Y=Z+G+E$ obey the two-error
hypotheses. Allow $Z$ to be a sum of $m$ complex tensors, each bounded
on every site cut by the corresponding rank of one fixed shared
tensor $T$. This includes independent choices of pointwise linear maps
on $T$, with all occurrences at a site grouped. If the retained
fraction $\rho$ of the two-error theorem is positive, [Approx.cutValue_le](../../TDCSG/Tensor/SharedSum.lean) gives

$$
w(Y) \le w(T) + \Delta(\operatorname{sites}(Y))\log_2(m/\rho).
$$

In particular, when $T$ is a wire product its cost is weighted length.
For a sequence of approximations to powers, fixed target sites, negligible
bits of denominator per congruence bit, vanishing relative norm error
and subexponentially many summands imply a lower bound of $w(Y)$ per
copy in the limit.

[SharedEnergy](../../TDCSG/Tensor/SharedEnergy.lean) applies the identity
block estimate on every cut with the same energy budget. In detail,
$Z$ lies on the grid $2^{-b}\mathbb Z$, $G$ on $2^d\mathbb Z$ with
$b\ge0$, $d>0$ integers, and $\|E\|_F\le\epsilon\|Y\|_F$ with
$0\le\epsilon<1$. The retained fraction is

$$
\rho=(1-\epsilon^2)
\frac{d-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{d+b}.
$$

A nonzero real minor of $Z$ survives extension of scalars. Rank
subadditivity over the complex numbers then gives
$\rho r_Y(U)\le m r_T(U)$. Pay the extra logarithm only on cuts that
separate target positions. Their integrated measure is the target span
$\Delta$. [SharedLimit](../../TDCSG/Tensor/SharedLimit.lean) checks the
power coordinates entry by entry and proves the limiting conclusion
for any positive tolerance. The profile can vary with the power.

## Research target for different wire profiles

The following unrestricted conclusion remains separate from
`common_profile_bound`. Fix finite sites in the plane and a nonzero
product $Y$ of shared indices on them. For each $n$, decompose
$Y^{\otimes n}=Z_n+G_n+E_n$ with the preceding grid and error conditions,
$b_n/d_n\to0$ and $\epsilon_n\to0$. Suppose
$Z_n=\sum_{j=1}^{m_n} A_{nj}(T_{nj})$ over the complex numbers with
$\log_2 m_n=o(n)$, each $T_{nj}$ a wire product on the sites and
each $A_{nj}$ a product of local linear maps. Allow the endpoints,
multiplicities and alphabet sizes of all wires to vary with both indices.
Prove that for every $\eta>0$, eventually some $j$ satisfies
$w(T_{nj})\ge n(w(Y)-\eta)$. A bound on the cost of a single profile
dominating every summand need not imply this conclusion.

The obstruction is already visible in the exact direct sum rule.
Consider three sites at the vertices of a unit equilateral triangle.
Each cut isolating one site has integrated weight $1/2$, by symmetry
and the unit segment normalization. The span is $3/2$. A wire of
dimension two on $AB$ has one-site ranks $(2,2,1)$, and one on $BC$
has ranks $(1,2,2)$. Put them in separate local blocks at all three
sites. Their direct sum has ranks $(3,4,3)$ by block diagonality.
For the cut integral $H$, the candidate exponential $2^{H/(3/2)}$
therefore gives $36^{1/3}$ on the direct sum, strictly above the
required $2\cdot 4^{1/3}$. This is a written example. The matrix
bounds alone can select different maximizing summands on different cuts.
With ordinary norm error the laminar estimate selects the same summand
across disjoint or nested cuts. It yields the planar price for collinear
or three-site placements and, by written uncrossing, for a single target
support or noncrossing support hulls in strictly convex position.
[Laminar cuts and crossing control](tensor-laminar.md)

The [arithmetic laminar estimate](tensor-laminar-field.md) gives
simultaneous ranks over any field in the exact case and in
characteristic zero with divisible error. With both errors, the
written sampling argument covers a cut splitting all used labels
and $b=o(n)$ at power $n$. The [permutation tests](tensor-laminar-power.md)
cover sufficiently large $q$ even on a triangle without a common
splitting cut. In the common split case the two arguments together
give the asymptotic price bound for $q\ge1$ and $b/q\to0$ under
the stated growth and error hypotheses.
[Independent review](referee-report-power-grid.md)

The broader spectral statements are in
[*Arithmetic tensor geometry*, §§1–2 and the appendix on abelian codes](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex).
Their ordinary spectral systems satisfy a direct sum law. Identifying a
cut integral with their value on specific tensors requires a separate
argument. The related [flat diagonal law](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean)
uses joint convexity on geodesics as input. The rank and integration
proofs here use neither that result nor a postulated spectral evaluation.
