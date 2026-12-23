# A fixed disk pair with every finite permutation and no group law

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take the [two-disk system](https://arxiv.org/abs/2302.12950) at $-1,1$.
Fix even orders $m,n\ge4$ with $P=\mathrm{lcm}(m,n)\notin\{4,6\}$ and
one radius $r\ge128$. Examples include $(4,6)$ and $(8,8)$.
All formal results below are in [SpinWrap](../../TDCSG/Physics/SpinWrap.lean).

* For each $k$ there are $k$ distinct sites in $B(0,1/10)$ on which
  every permutation is realized by one signed disk word, preserving
  the moving-frame coordinates of **every** spinor.
* Given any finite set of distinct free-group words, a common
  substitution of disk words makes their endpoints at one seed
  pairwise distinct. The spin coordinates remain unchanged.
  Consequently no nonidentity word is a law of the planar group.

These are [every_size, distinguish and no_law](../../TDCSG/Physics/SpinWrapLaw.lean).
The substitution may depend on the finite set. A register gives a
quotient of its setwise stabilizer by restriction. There is no claim
of an embedded symmetric group, a free subgroup or positive entropy.

## The suffix correction

Write $\lambda=e^{-2\pi i/m}$. Let $M$ be the additive group of
unrestricted translations with trivial lifted phase. For every
admissible pair of orders this group is dense. A nonzero commutator
translation can be rotated by $e^{-2\pi i/P}$ using a Bézout word.
Subtracting a suitable signed rotation repeatedly yields arbitrarily
small nonzero shifts. Rounding toward a target with the nearest
common-root direction gives density.
[Translation proof](../../TDCSG/Physics/SpinWrapDensity.lean)

Use an access translation, one conditional left turn and a common
active suffix of slope $\eta$ to form $G$. The two branches have
slopes $\eta$ and $\eta\lambda$. For small $d\in M$ use chronologically
$$
G,\quad T_{\eta d},\quad G^{-1},\quad T_{-d}.
$$
Conjugation by the unrestricted suffix supplies $\eta d\in M$.
[Single-site spelling](walls-mixed-spelling.md) respells the shifts
with a common margin. On either strict branch, compare $G(x)$ to
$G(x+gd)$, with $g=1$ if idle and $g=\lambda^{-1}$ if active.
The difference in outputs is $\eta d$ and both phases agree. Thus
literal inversion gives $x+(g-1)d$ after the last translation and
restores every spinor. Replacing the middle shift by $d$ leaves an
idle drift $(\eta^{-1}-1)d$.
[correction](../../TDCSG/Physics/SpinWrapCorrection.lean)

**Explicit clearance.** Place the cut at $-1+r e^{i\pi/m}$.
The other branch has the opposite angle. Write either entry as
$x-1$, with $|x|=r$ and $\Re x\ge0.7r$. Use 31 alternating half turns
starting on the right. Their tests pull back to $|x-b|$ for
$b=2,4,\ldots,62$. Squaring gives $r^2-b(2\Re x-b)\le(r-1)^2$.
The output is $63-x$ of norm less than $r-26$. Thus both branches
have room for unit perturbations. Access at $r-1/2$ and replay at
$r$ give the radius-$1/10$ patch. The suffix has $\eta=-1$.
[even_patch and sweep_slope](../../TDCSG/Physics/SpinWrapEven.lean)

**Moving one site.** Vary the placement on the chosen site's test
circle. Each other site rules out at most two points of that arc.
Two nearby strict placements from $M$ agree at all the other sites
and disagree at the chosen site. Compose the first correction with
the inverse of the second. All unwanted shifts cancel. This works
for every sufficiently nearby source and target with difference
in $L=(\lambda^{-1}-1)M$.
[isolate](../../TDCSG/Physics/SpinWrapIsolation.lean)

Remove the stationary sites from the ball. In this connected set
the relation “all compatible pairs in some neighbourhoods of the
two points can be matched” is locally true and symmetric.
It is transitive because the two middle neighbourhoods intersect
the required dense coset. For finite lists, move one site to a
temporary position avoiding both lists, recursively match the
remainder with that position fixed, then move it to its target.
[finite_matching](../../TDCSG/Physics/SpinWrapMatching.lean) permits
additional fixed fibres. It requires injective lists and differences
in $L$. General affine labels and clustering from the entire closed
union remain open in this formalization.

**Finite word tests.** Place the vertices of the free group on a
countable alphabet in one correction class. To evaluate finitely
many words by left multiplication from the identity, match the
finite list of required edges for each generator. For an inverse
step include its reversed edge in the forward list. This proves the
simultaneous result directly. Compare [Abért's separation criterion](https://arxiv.org/abs/math/0306364).
Here the partial matchings are local and carry spin data.

**Block cost.** The formal bound groups endpoints by slope so the
seed cancels in their differences. The cyclotomic norm then gives
$O(B^{\varphi(P)-2})$ possible endpoints per site for $B$ signed
blocks at fixed orders and radius. For the spin-preserving matching
above, the stronger bound uses the target radius $q=1/10$ and only
phase one. The $2\cdot3^k-1$ free words through length $k$ require an
exponential substitution budget even with any fixed number of probes.
A fixed pair of disk words has collisions on every finite tuple of
whole spin fibres. The least budget achievable by simultaneous matching
remains open.
[Bound and experiments](physics-finite-freedom.md) ·
[Lean](../../TDCSG/Physics/FiniteFreedom.lean)

## A signed control on the contact register

For the separate [table experiment](physics-tetrahedron.md), keep
the same strict contact and working registration as
[TetrahedronDisk](../../TDCSG/Physics/TetrahedronDisk.lean).
A three-cycle brings one working label to the contact. A full right
turn marks that label, and the inverse three-cycle restores its
position. Multiplying these masks and compiling a permutation gives
any signed permutation on the working register.

Choose a sign independently per fibre and attach it to the step
into coordinate zero. From index $i$ in a fibre of size $k$, power
$j\le k$ carries the chosen sign exactly when $i+j\ge k$. Uniform
powers $0,\ldots,k-1$ still give exactly the table projection by
position readout, including all three colours. At power $k$ the
position is restored with the chosen sign on every spinor.
[cycle_powers and disk](../../TDCSG/Physics/SpinWrapCycle.lean)

The sign cancels from a single spin density matrix. A balanced
coherent comparison of the lap with a matched reference, with
normalized environmental records $u,v$ and identical remaining
system output, has bright probability
$(1+\sigma\Re\langle u,v\rangle)/2$. Identical records give perfect
contrast. Orthogonal records erase the contrast. These are the
identities [density_entry and bright](../../TDCSG/Physics/SpinWrap.lean).
Coherent controls, matched phases and the record overlap are
apparatus assumptions. Compare the use of a reference beam in
[Rauch et al.](https://doi.org/10.1016/0375-9601(75)90798-7).

## Replay

Run `lake build TDCSG.Physics.SpinWrap` and
[`lake env lean --run scripts/physics/SpinWrap.lean`](../../scripts/physics/SpinWrap.lean).
The script evaluates 23,348 signed blocks at $(8,8)$ and $r=128$ in
exact integer coordinates over $\mathbb Q(\sqrt2)$. It moves zero,
fixes four nearby sites, checks zero net spin exponent at all five,
and rejects rim ties. The incorrect single placement yields $-2d$
on the idle origin. Separately 45,920 finite comparisons test both
wrap choices through length 40. The general existence proofs are
noncomputable.
