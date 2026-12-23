# Independent review of marked disk returns

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The marked-return synthesis passed review after correction of the angular
conditioning claim. The symmetry restriction matters. Odd symmetric phase
pairs need a menu of logarithmic size to bound the condition number
uniformly in the cut. For unrestricted pairs this bound holds at even bin
counts, and a single orthogonal pair suffices at odd bin counts.
[Synthesis](physics-marked-returns.md) ·
[Plate 13](../figures/physics/README.md#13-which-edge-changed)

## Geometry and exact arithmetic

1. The selected trajectory is a fixed point of a power of the two-block
   physical word. The auxiliary reflection after each block makes the
   odd-start radius a physical radius about one and reverses the side there.
   The winding bands have clearance on both sides of each cut. With
   $N=M+2$, the midpoint between the bands at $M/4$ and $M/4+1$ is exactly
   $1/4$ in the logistic profile coordinate. The side multiplicities
   multiply on every edge including the closing edge. The tangent coding
   gives a unique marked point even for records that repeat a shorter cycle.
   The lower bound on geometric angle follows from $X\le 2/3$ and
   $|Y|\ge\sqrt{h/(2N)}$ at the normalized point $X+iY$.
   [Tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width)
2. The tridiagonal inverse uses opposite boundary conditions at its two
   ends. The discrete Green function has the claimed jump as can be
   checked by multiplying the two homogeneous solutions. Its product
   on the diagonal has a constant part and a part antisymmetric under
   reflection. Centering removes the constant part, and the antisymmetric
   part is a successive difference of the Cayley fractions. Summing gives
   the cosine ratio. The integer refinement sends $v$ to $v^k$.
   Taking successive differences of prefixes extends the identity to
   copied zero-sum weights. At the quarter cut the calibrated ratio is
   independent of $M$ and has coefficients $3/32,19/512,307/20480$
   through degree six. The two displayed $L$-values have the correct
   factors from the earlier continuum normalization.
   [Resolvent and refinement](physics-marked-returns.md#the-quarter-cut-at-two-resolutions) ·
   [Continuum calibration](physics-dyadic-return.md#from-one-finite-system-to-the-continuum)
3. With known gain the first two moments give $x=a(M-a)$ and $M^2+x$
   for an interior cut. With unknown nonzero gain, the first three
   moments can be expressed in the $t=2\arctan z$ coordinate by a
   triangular change. Their ratios give $S=M^2+x$ and
   $T=3M^2 S+x^2$. The discriminant $4T-3S^2=(3S-2x)^2$ has its
   positive root throughout the physical range, so the inversion
   recovers both the reflected cut pair and the gain. The 13- and
   14-bin collision verifies the failure of two periods in general.
   Endpoint cuts give zero after the prescribed centering.
   [Recovery of scale and cut](physics-marked-returns.md#which-scale-and-cut-were-observed)
4. The rational return series is determined by its degree bound and
   exact moments. For an odd symmetric rotation the coefficient on the
   reflected residue acquires the opposite sign at the denominator
   $1-X^M$. Adding and subtracting the two evaluations isolates each
   monomial over that common denominator. The midpoint and the zero
   residue have the respective separate contributions stated in the
   guide. The other pairs have disjoint residue support. Inside the
   unit disk both evaluations avoid the poles, and reciprocal symmetry
   identifies the two Cayley square-root choices. The observer supplies
   the character weights and Mellin integral. Absolute convergence in
   $\Re s>1$ identifies the ordinary Dirichlet series, to which the
   existing continuation theorem applies.
   [Two-phase reconstruction](physics-marked-returns.md#even-physical-returns-give-the-full-dirichlet-family) ·
   [Periodic continuation](holonomy-periodic-series.md)
5. For the odd symmetric menu the two singular values follow by the
   sum and difference of rows. The proposed power of two moves the
   smaller angular distance into the required octant, and pigeonholing
   on a fixed grid proves the logarithmic lower bound. For a general
   pair the angle in the singular values is
   $(M/2-a)(\theta_1-\theta_2)/2$. When $M$ is even the same grid
   argument applies to the integer $M/2-a$. When $M$ is odd, angles
   zero and $\pi$ give the cleared rows $(1,1)$ and
   $((-1)^a,-(-1)^a)$ for every noncentral pair. This corrects the
   assertion that the lower bound extended to arbitrary pairs at
   every size. The bound is for the cleared residue system. An error
   bound from inexact moments through rational reconstruction remains open.
   [Corrected angular claim](physics-marked-returns.md#angular-resolution)
6. Normalizing an individual unshifted cut at the coefficient of
   $v^1$ forces depth one up to reflection. Complete multiplicativity
   would require nonzero coefficients on every unit modulo $2M$.
   Surjectivity of unit reduction and the two visible residues force
   $\varphi(M)\le2$. At odd $M$ the sign change under translation by
   $M$ contradicts multiplicativity at $2(1+M)$, even for linear
   combinations. At even $M$ the sum and difference cover each
   anti-periodic residue pair, including the separate midpoint where
   appropriate. A character in this space takes $1+M$ to $-1$.
   The checked list of individual cuts is exactly the one in the guide.
   [Unshifted cuts](physics-marked-returns.md#which-unshifted-cuts-are-characters)

## A changed edge and a second marked site

1. For one noncentral directed edge the rank-one resolvent update has a
   denominator independent of location. For endpoints $s<t$ its
   diagonal numerator uses the two truncated steps $h_s,h_t$.
   Since $h_s h_t=2h_s$, every needed alternating prefix sum depends
   only on whether each endpoint has entered the prefix. At fixed
   width this is the binary test $s\le\min(a,M-a)$. Its first
   physical count already gives the test after accounting for the
   total. A sequence of adaptive cuts gives binary search and fixed
   cuts can each add only one partition boundary. For the unsigned
   trace the first difference gives $2\eta$. The second has the
   strictly increasing depth term $(s-1)(M-s)$ on the relevant half
   of the grid. Transposition of the unsigned transfer accounts for
   the remaining reversal. For the original eight-bin example the
   changes at period two are $118$ and $310$.
   [One-side perturbation](physics-marked-returns.md#one-changed-edge-gives-one-comparison-per-signed-cut)
2. For the finite gate, the unrestricted list separates the eigenmodes
   because the squared eigenvalues are distinct and positive. Its
   null profiles are symmetric and zero-sum. The gated difference
   reduces to the first $L=M-b$ bins and expands on the half-grid
   cosine basis. The last $M$ coefficient indices fold onto the first
   $M$ with opposite sign. If $L\le b$, the folded relation bounds the
   largest modulus in the prefix by half itself. If $L>b$, the
   reflection first makes the coefficient profile periodic with
   step $2b$ over its available indices. The same bound follows on
   those first $2b$ entries, including index zero via an odd reflected
   index. Reflection of the profile kills the opposite prefix.
   On the central support all predecessors pass the gate. The
   remaining reflection degrees of freedom with one sum constraint
   give the stated kernel dimension. The full-width and one-bin
   cases satisfy the formula.
   [Finite gate proof](physics-marked-returns.md#proof-on-the-half-grid)
3. In the continuum the integrated eigenmode gives one additional
   reciprocal frequency, so the series may be tested termwise even in
   the first physical period. Successive dominance separates the
   modes. After a high-frequency limit gives the constant constraint,
   the odd cosines impose the second reflection on the piecewise
   function $h$. The two reflections give period $2b$ with zero mean.
   This also describes the infinite-dimensional kernel of a single
   gated list. Below and at half width, the unrestricted reflection
   compares the essential suprema on a half period and on a full period.
   Above half width, the tent map preserves measure on the excluded
   prefix and forces that prefix to vanish. The surviving central
   profiles are exactly the symmetric mean-zero profiles on $[1-b,b]$.
   [Continuum gate proof](physics-marked-returns.md#a-fixed-aperture-in-the-continuum)
4. The established sharp inverse norm $2\cdot4^{M-1}-1$ applies to
   the one-bin anchored list with uniform absolute error per raw
   reading. Alternating errors attain it. The reported values $127$
   and $32767$ follow by substituting four and eight bins. The best
   attainable error with the full second list available remains open.
   [Stability argument](physics-radial-scan.md#stability-for-raw-weighted-counts)

## Verification and scope

The standalone Std experiment passed with `--check`. I regenerated
the SVG in a scratch directory and compared it byte for byte. The SVG
parsed as XML and rendered at $1400\times804$. I inspected the full
raster. The sign legend, two edge labels, phase angles, rank and
amplification values are legible in the rendered figure.
[Script](../../scripts/physics/MarkedReturns.lean) ·
[Reproduction instructions](physics-marked-returns.md#reproduce-the-experiment)

An independent exact rational calculation checked the cosine fraction
at every interior cut through 16 bins through degree twelve. It reproduced
the calibrated coefficients and the 13- and 14-bin gain collision.
A binomial computation checked 121 refinements through 24 bins.
For every gate through 16 bins I checked the joint rank and annihilation
by a basis of predicted kernel vectors. I solved each one-bin inverse
through 12 bins, recovering the maximum absolute row sum and the
simultaneous alternating extreme. I checked both orientations of each
noncentral edge through 12 bins for eight physical periods and four
nonzero weights, two corresponding to literal side changes. Direct
cyclic label enumeration gave 57 signed and unsigned comparisons at small
sizes. An independent residue calculation tested 16,256 angular cuts
through modulus 256 and checked multiplicativity of all normalized
individual unshifted candidates through 48 bins.

The aggregate build passed 10,282 jobs under Lean 4.36.0, replaying
the 20 existing unused-tactic warnings in the eightfold and twelvefold
critical-radius modules. `lake test` passed all 4,654 checks and
replayed 16 animations without engine errors or labels closer than
three pixels. Fresh clients of `TDCSG.Physics` and
`TDCSG.Continuation` checked the eight-bin baseline signed total and
centered quarter cut at arbitrary period. Seven representative axiom
checks covered the decorated count, anchored injectivity, signed powers,
unsigned substitution and inverse, and periodic continuation. The
reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
The prior kernel replays cover the original declarations. The current
transfer experiment is finite computation, and the new synthesis
consists of written arguments over those results. The geometric coding
is a written argument and the spin comparison presupposes the specified
matched reference.
[Radial scan replay](referee-report-radial-laminar.md#build-clients-and-kernel-replay) ·
[Signed and dyadic replay](referee-report-dyadic-spin.md#verification-and-replay) ·
[Periodic replay](referee-report-periodic-series.md#public-checks)

The aperture threshold gives a concrete next test for overlapping
readouts. At fixed periods compare the optimal worst absolute error
from the full list together with a one-bin gate and with a half-width
gate. The exact joint kernel alone leaves this optimization open.
