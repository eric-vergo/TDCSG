# Capacity from a common occupation support

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

In the fivefold area model, an isometry from logical letters indexed by
a finite type $J$ into sectors indexed by a finite type $I$ has
$|J|\le |I|$ under two conditions. Within each sector the squared
amplitudes have pairwise disjoint compact essential supports, and the
logical letters have equal occupation probabilities at each weight-zero
lattice site. The sector radii lie above the first critical radius.
The upper bound allows repeated radii and letter-dependent sector
masses. The original area codes attain it for every positive finite
count and every list of distinct above-critical radii.
[`card_le_of_lattice`, `exists_sharp`](../../TDCSG/Physics/SectorBound.lean)

## From occupation to support

For a nonnegative integrable density $f$, its essential support is the
closed support of area restricted to $\{f\ne 0\}$. For a compact window
$K$ this gives $W=\operatorname{supp}(\mathrm{area}|_K)$, so an isolated
point of $K$ carries no occupation signal. If $f$ has compact essential
support $A$, the support of $f*\mathbf 1_K$ is $W+A$. The proof also
works for a nonnegative integrable mask bounded by one with compact
essential support. Outside the sum the integrand is zero almost
everywhere. For the reverse inclusion, restrict each density to a
small ball about its support point. Both restricted masses are
positive, so Fubini gives their convolution a positive total mass.
That convolution is positive somewhere near the chosen sum and is
bounded by the original convolution.
[`tsupport_conv`](../../TDCSG/Physics/SectorBoundSupport.lean)

In sector $i$, multiplying a state by the occupation projection at
physical input $z$ gives the integral of its squared modulus against
$\mathbf 1_{K_i}(z-x)$. Summing over sectors gives the profile of that
logical letter. The profile is continuous by $L^1$ approximation of the
density by bounded continuous functions. Convolution against a mask
bounded by one turns an $L^1$ error into a uniform error. The points
$z=2P(a)$ for weight-zero labels $a$ are dense, so equality at those
points gives equality everywhere. The integral of the profile is
$\sum_i |K_i|\|\psi_i\|_2^2>0$ for any nonzero state $\psi$ at the stated
radii.
[`continuous_conv`](../../TDCSG/Physics/SectorBoundSupport.lean),
[`site_density`, `profile_eq_of_dense`, `profile_ne_zero`](../../TDCSG/Physics/SectorBound.lean)

## Counting sectors at a norm maximum

Let $A_{ki}$ be the essential support of logical letter $k$ in sector
$i$. Positivity gives the same nonempty compact support
$T=\bigcup_i(W_i+A_{ki})$ for every $k$. Choose $z\in T$ of maximal norm.
For each letter choose a sector and a representation $z=w+x$ there.
If two letters choose the same sector with representations $w+x=v+y=z$,
then $w+y$ and $v+x$ are in $T$. They are $z+(y-x)$ and $z-(y-x)$.
The parallelogram identity and the norm maximum force $x=y$. Separation
excludes that shared offset, making the choice of sectors injective.
It suffices to have separation at the offsets that contribute to this
one maximum.
[`tsupport_profile`, `offset_eq_of_isMaxOn`, `card_le_at_extreme`](../../TDCSG/Physics/SectorBound.lean)

The lower bound uses the continuous codes from the
[area construction](physics-diffuse-window.md). Their closed amplitude
supports are separated, hence so are the essential supports of their
squared amplitudes in the Hilbert space. Their occupation compressions
are scalar on every logical superposition for every physical input.
Li and Boyle use Euclidean orbit superpositions of distinguishable
tilings and a spatial erasure criterion. Here the physical register
uses area measure on offsets and the observations are specified
multiplication projections.
[`code_supports`, `exists_sharp`](../../TDCSG/Physics/SectorBound.lean),
[Li and Boyle, §III](https://arxiv.org/abs/2311.13040)

## Overlapping amplitudes

The comparison of diagonal probabilities alone fails for arbitrary
isometries. An orthonormal plus/minus pair made from two disjoint,
equal-mass packets in one sector has identical squared amplitudes.
Also, two densities with pointwise vanishing product can have touching
closed essential supports. This can defeat the injection at a shared
extreme offset even when each offset belongs to at most one logical
letter almost everywhere. The touching-packet control establishes
the distinction between the support hypotheses.
[`qubit_equal_diagonals_one_sector`, `touching_is_not_separated`](../../scripts/physics/SectorBound.lean)

The capacity question for arbitrary isometries with **full scalar
compression** remains unresolved here, even with compact supports
when sector amplitudes overlap. For such an encoder let $a_i(x)$ be
the vector of complex logical amplitudes in a sector, conjugated so
that its outer product represents the logical measurement matrix.
Scalar compression then requires
$\sum_i \int \mathbf 1_{K_i}(z-x)a_i(x)a_i(x)^*\,dx=p(z)I$.
Each integrand has rank at most one, but a sector integral can have
larger rank when the amplitude direction varies with $x$.

A next Lean test is to assume that the normalized rank-one matrix
$a_i(x)a_i(x)^*/\|a_i(x)\|^2$ has a limit at the unique contributing
offset for each sector at the norm maximum of the trace profile.
With compact supports, the swap argument forces all contributing
offsets to approach that sector's offset as $z$ approaches the
maximum. Along positive-profile inputs, dividing by the trace and
taking a subsequence of the sector weights should give $I/|J|$ as
a convex combination of at most $|I|$ rank-one matrices. Formalizing
this limiting argument would identify what boundary regularity can
replace separation and leave oscillating directions as a separate
test.

## Lean checks

The [public script](../../scripts/physics/SectorBound.lean) rules out three
separated logical letters in two sectors, instantiates a code at
three distinct radii, checks arbitrary compact windows and the
zero-area singleton, and tests the touching and equal-diagonal
examples. The axiom audit reports `propext`, `Classical.choice` and
`Quot.sound` for the checked declarations.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/physics/SectorBound.lean
~~~
