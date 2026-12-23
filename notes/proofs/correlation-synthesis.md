# Which observations preserve the distinction?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

In a fivefold chart at radius four, one occurrence of a particular
ordered pair identifies an exceptional orbit. Its limiting frequency
is zero, just as in every other eligible orbit. In the area
representation, two occupied sites can identify one of two logical inputs with conditional confidence arbitrarily
close to one. The probability of seeing the hit can be arbitrarily small.
In an arithmetic experiment, sampling infinitely many regularly spaced
frequencies can miss a transcendental reading, while a suitable finite
sample detects it.

Each result depends on what the observer keeps. We give the exact
arithmetic criterion first, then compare the information in ordered
records, spatial averages and conditional probabilities. The main
statements refer to Lean proofs. Written consequences and outside
comparisons are identified separately. The [paired figures](correlation-plates.md)
show the exceptional pair and a joint hit with posterior confidence one
and unconditional probability at most $1/18$ under equal priors.

## A stride criterion for Mahler residues

Fix integers $b\ge2$, $d\ge1$, $k\in\mathbb Z$ and a rational
polynomial $p=\sum_{n>0}p_n X^n$ with zero constant term. Consider

$$
S_p(x)=\sum_{j\ge0}p(x^{b^j}),\qquad
F_p(s)=\frac{\sum_{n>0}p_n e^{-s\log n}}{1-e^{-s\log b}},
\qquad s_k=\frac{2\pi i k}{\log b}.
$$

The measured quantity is $y_k=(\log b)\operatorname{Res}_{s_k} F_p$.
It equals the numerator at $s_k$. Its vanishing means that the
singularity is removable. Otherwise the pole is simple. Evaluating
the quotient at the point in Lean gives zero in either case. The Mellin
transform of $S_p(e^{-t})$ on the right half-plane has the additional
factor $\Gamma(s)$, which matters at zero.
[Local and Mellin statements](holonomy-mahler-poles.md)

A *head* is a positive integer $m$ with $b\nmid m$. Its chain consists
of $m,mb,mb^2,\ldots$. Write $c_m=\sum_{j\ge0}p_{mb^j}$ and let $M$
count the nonzero totals. Call $d$ **good for $b$** if no prime $q\mid d$
admits an integer $a\ge1$ with $b=a^q$.

**Theorem.** For each fixed starting index $k$, the following conditions
are equivalent.

1. The stride $d$ is good for $b$.
2. The numbers $u_m^d$ are pairwise distinct on the heads, where
   $u_m=\exp(-2\pi i\log_b m)$.
3. For every such $p$, all chain totals vanish if and only if
   $y_{k+dj}=0$ for $0\le j<M$.

A known upper bound on $M$ also works in the good case. At a bad
stride, for **each** $k$ there is a polynomial of degree below $b$ with
a nonzero chain and $y_{k+dj}=0$ for **all** $j\in\mathbb Z$. The
polynomial may depend on $k$.
[`good_iff_injOn`](../../TDCSG/Continuation/MahlerStrideNodes.lean),
[`good_iff_tests`](../../TDCSG/Continuation/MahlerStrideRecovery.lean),
[`blind`](../../TDCSG/Continuation/MahlerStrideCollision.lean)

**Proof.** Grouping terms along the chains gives

$$
y_{k+dj}=\sum_m c_m m^{-s_k}(u_m^d)^j.
$$

A collision gives $m^d b^l=n^d$ for some $l\ge0$, after exchanging
the heads if necessary. Thus $d\mid l\,v_p(b)$ at every prime $p$,
where $v_p$ counts its multiplicity. Every prime dividing
$d/\gcd(d,l)$ divides all those multiplicities. Reassembling the prime
factorization would make $b$ a perfect power of that prime exponent.
Goodness therefore forces $d\mid l$, and the two heads must coincide.

With distinct nodes, the first $M$ samples form an invertible
Vandermonde system on the surviving heads. To recover the individual
totals, supply any finite set $H$ of candidate heads containing the
survivors, with distinct sampled nodes on $H$. Let $h=|H|$ and let $L_m$
be the polynomial of degree below $h$ taking value one at $u_m^d$ and
zero at the other sampled nodes. Then

$$
c_m=m^{s_k}\sum_{j=0}^{h-1}[X^j]L_m\, y_{k+dj}.
$$

[`decode_residue`](../../TDCSG/Continuation/MahlerStrideRecovery.lean)
needs only this local distinctness. Testing for zero uses just a count
bound, even when the locations are unknown.

Conversely, take $b=a^q$ with $q$ prime dividing $d$. The heads
$1,a,\ldots,a^{q-1}$ are distinct and strictly below $b$. On the whole
progression $a^{-s_{k+dj}}$ is a fixed $q$th root of unity $\zeta$.
For $\zeta=1$ take $X-X^a$. Otherwise take $\sum_{i<q}X^{a^i}$.
The first witness cancels by subtraction and the second by the finite
geometric sum. In both cases the chain at one has total one. This also
explains why coprimality of $b$ and $d$ gives the wrong test. Base two
allows even strides. At base 64, stride nine fails and stride five works.
[Checked examples](../../scripts/continuation/CorrelationSynthesis.lean)

## Arithmetic dimension and sample cost

No input $x$ was needed above. For **real algebraic** $0<x<1$,
the [value theorem](holonomy-mahler-value.md) identifies vanishing of
all the totals with algebraicity of $S_p(x)$. The bad-stride example
therefore hides a transcendental value simultaneously at every allowed
input. At a [transcendental input](../../scripts/reviews/ScaleChainReview.lean)
one can have $S_X(x)=1/2$ at base two despite a pole at every mode,
while $S_{X-X^2}(x)=x$ has every mode removable.

Starting at zero saves samples. Since $y_{-k}=\overline{y_k}$, the
indices $0,d,\ldots,Nd$ supply a block of length $2N+1$. For good $d$
this decides cancellation whenever $M\le2N+1$. A common degree bound
$D$ leaves at most $H_D=D-\lfloor D/b\rfloor$ possible heads. For
any finite family $p_i$ with this bound and zero constant term, take
$N=\lfloor H_D/2\rfloor$. Then

$$
\dim_{\mathbb Q}\operatorname{span}\{[S_{p_i}(x)]\}_i
=\dim_{\mathbb Q}\operatorname{span}\{(y_{dj}(p_i))_{j=0}^N\}_i,
$$

where brackets on the left denote classes modulo algebraic reals.
Indeed the test applies to every rational linear combination. The
formal columns use unscaled residues, which have the same rational
relations. The dimension is over $\mathbb Q$ even on the complex side.
For $b=d=2$ and $D=100$, 26 nonnegative samples per polynomial suffice.
[`chainTest_iff_half` and `finrank_weighted_eq_column`](../../TDCSG/Continuation/MahlerStride.lean),
[`dyadic_rank`](../../scripts/continuation/CorrelationSynthesis.lean)

The centered bound is sharp **over varying bases with a positive upper
bound on the number of heads**. For $N>0$ take $d=1$, $b=2^{2N}$ and

$$
p=\sum_{i<2N}(-1)^i X^{2^i}.
$$

There are $2N$ surviving heads. The samples $0,\ldots,N-1$ all vanish,
by summing powers of $-\exp(-2\pi i k/(2N))$. This example also fits
a budget of $2N+1$ heads. One head needs one sample, as $X$ shows.
If the guarantee must cover every starting index, the worst case uses
$M$ samples for a budget of $M$ heads.
At base $2^M$ the sum of the $M$ monomials $X^{2^i}$ with positive
unit coefficients vanishes at indices $1,\ldots,M-1$. These rational
examples leave the shortest test at a prescribed base and degree open.
[`sharp_centered`](../../scripts/continuation/CorrelationSynthesis.lean),
[`sharp_blocks`](../../scripts/continuation/MahlerPoles.lean)

**Written comparison for real weights.** Fix $h>0$ known heads with
distinct sampled nodes, allowing arbitrary real chain totals. The
zero sample is real, and each further complex sample imposes at most
two real linear equations. Thus there is a nonzero kernel if $2N+1<h$.
If $2N+1\ge h$, conjugation and the same Vandermonde inversion recover
all weights. The dimension argument alone gives no rational vector in
the kernel. The alternating examples above supply rational obstructions
with specially chosen nodes.

**Outside perspective.** The chain totals are the positive-exponent
case of the discrete residues at infinity in
[Arreche and Zhang, Definition 4.1 and Proposition 4.2](https://arxiv.org/pdf/2202.09805#page=10).
Here complex analytic residues measure combinations of those totals.
Raising nodes to a stride and the resulting ambiguity are familiar in
[Batenkov's decimated Prony systems, Remark 2.12](https://arxiv.org/pdf/1308.0753#page=7).
The criterion above exploits the arithmetic of the allowed nodes and
exhibits rational witnesses for every origin. These comparisons establish
context without asserting priority.

## Precision at bounded degree

For two heads $m<n\le D$ and a good stride, the following estimate
avoids a search for the closest pair of sampled nodes.

$$
|u_m^d-u_n^d|\ \ge\ \frac{4}{(D^d+1)\log b}.
$$

Choose the nearest integer $l$ to $d\log_b(n/m)$. Then $l\ge0$ and
$Y=m^d b^l$ differs from $X=n^d$ by injectivity. If $Y>X$, the log gap
is at least $\log(X+1)-\log X\ge1/(X+1)$. If $Y<X$, interchange the
integers to obtain the same lower bound. Their log gap divided by
$\log b$ is at most $1/2$. On this interval the chord of the unit
circle for a fraction $t$ of one turn has length at least $4|t|$.
Multiplication by $b^l$ does not move the node.
[`node_gap`](../../scripts/continuation/CorrelationPrecision.lean)

Use $h\ge1$ candidate heads up to $D$. Each linear factor
$(X-u_n^d)/(u_m^d-u_n^d)$ of $L_m$ has coefficient absolute sum at most
$A=(D^d+1)\log b/2$. The product has coefficient absolute sum at most
$A^{h-1}$. Hence errors of at most $\varepsilon$ in each of $h$
**scaled residues** give absolute errors at most $A^{h-1}\varepsilon$
in every chain total, uniformly in the starting index.
[`basis_bound` and `uniform_error`](../../scripts/continuation/CorrelationPrecision.lean) ·
[`decode_error`](../../TDCSG/Continuation/MahlerStrideRecovery.lean)

**Written consequence.** Suppose a known positive integer $Q$ clears
all coefficients of $p$. Every $c_m$ lies in $Q^{-1}\mathbb Z$.
With all $h=H_D$ possible heads and $D\ge1$, rounding the real parts
to this lattice recovers the totals if
$2Q A^{h-1}\varepsilon<1$. For a centered block one can reflect the
samples by conjugation and choose $h$ consecutive stride positions.
Conjugation preserves the absolute error. This bound concerns errors
in the data with exact arithmetic in the decoder. It supplies no bound
on floating-point arithmetic inside interpolation.

With unbounded degree, even coefficients $\pm1$ allow a failure of
uniform precision. For $b=2$ take $X^{2n+1}-X^{2n+3}$. Its two heads
are distinct and the value at $1/2$ is transcendental, but its residues
become arbitrarily small on any fixed finite menu as $n$ grows.
[`weak_residues`](../../scripts/continuation/MahlerPoles.lean)

## How an exponential obstruction gives simultaneous steering

The [exponential matrix estimate](physics-exponential-gram.md) and the
stride test both use invertibility of a Vandermonde matrix, in opposite
directions. The stride test extracts one coefficient from prescribed
moments. The exponential estimate starts with a nonzero integer vector
$a$ whose first moments are small. With $T>0$ and distinct real sites
$x_i\in[-1,1]$, one has

$$
\sum_{i,j}a_i a_j e^{T x_i x_j}
=\sum_{l\ge0}\frac{T^l}{l!}\left(\sum_i a_i x_i^l\right)^2>0.
$$

Some moment below the number of sites must be nonzero. If positive
integers $D,p$ satisfy $D,e^T\le2^p$ and every $D e^{T x_i x_j}$
is integral, then there are **at most $56p$ sites**. Indeed, beyond
that count the small-moment construction makes each signed column sum
smaller than $1/D$ in absolute value. Integrality forces every sum to
vanish, contradicting positivity. For the rectangular matrix $e^{T x_i y_j}$,
under the same scale and denominator bounds, with each list internally
distinct in $[-1,1]$ and more than twice as many columns as rows,
a zero count for real exponential sums gives the same row bound.
[`card_le`](../../TDCSG/Physics/ExponentialGramBasic.lean),
[`card_le_rect`](../../TDCSG/Physics/ExponentialGramSix.lean)

Why does the rectangular version matter? Real coordinates linearly
independent over $\mathbb Q$ generate distinct grid points. If all $e^{t v_i w_j}$
were rational for $t>0$ and separately $\mathbb Q$-independent real
lists $v,w$ of lengths three and two, grid products would have a
common denominator. Taking $N^2$ choices per row coordinate and $2N^3$
per column coordinate gives $N^6$ rows, $4N^6$ columns and a bit bound
$p=2KN^5$ for fixed $K$. Large $N$ contradicts the row bound. This
proves the real irrationality case of the
[six exponentials theorem](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SixExponentialsIrrationality.pdf).
The Lean conclusion is irrationality. Substituting $(1,u,u^2)$ and
$(1,u)$ thus forces an irrational value among $e^{tu^l}$ for
$0\le l\le3$ when $1,u,u^2$ are rationally independent. The symmetric
matrix alone gives the longer list through $l=4$.

In the [smooth experiment](smoothing-sigmoid-access.md), centres are
$0,1$. The left turn $f$ is continuous, injective on positive radii
and satisfies $0<|f(r)|<1/2$ there. The right turn is
$g(r)=s/(n(1+\exp((r^2-R_0^2)/h)))$ with $|s|=1$, $n\ge2$ and $h\ne0$.
One-point density first reaches an open set with $|z|\ne0,1$ where
the left phase $\xi$ avoids orders through twelve, and the opposite
distances $r_j=|\xi^j z-1|$ satisfy $r_3\ne r_4$. If the left turn is
rational, the cyclotomic degree of $\xi$ exceeds four. Hence
$1,u,u^2$ are independent for $u=2\operatorname{Re}\xi$.

Set $a_j=(r_{j+1}^2-r_j^2)/h$. Squared distance has just one angular
harmonic, so $u a_{j+1}=a_j+a_{j+2}$. Eight rational opposite readings
would make $e^{a_0},\ldots,e^{a_6}$ rational by division of consecutive
logistic exponentials. Three uses of the recurrence give rational
$e^{|a_3|u^l}$ through $l=3$, impossible since $a_3\ne0$. Thus after
entry at most seven further left moves give access to an irrational
turn, with no further move needed if the left turn is already irrational.
[Arithmetic and entry hypotheses](../../TDCSG/Smoothing/SigmoidAccessArithmetic.lean)

The [coordinate sweep](../../TDCSG/Smoothing/SigmoidSweepDensity.lean) now
gives simultaneous approximation of **any prescribed outputs at finitely
many distinct inputs** by one common forward word. This includes two
[logistic profiles](../../TDCSG/Smoothing/SigmoidAccess.lean) with
independent signs, orders at least two and nonzero widths. The
eight readings bound the local test. Neither entry nor simultaneous
steering comes with a length bound. The word maps are dense in the
product topology on all maps, yet area preservation implies that a
single sequence can converge to a prescribed constant only on a
[set of area zero](../../scripts/smoothing/SigmoidAccess.lean).

## What averaging and registration retain

Return to fivefold centres $-1,1$, with $R=\sqrt{3+\varphi}$ and
$\varphi=(1+\sqrt5)/2$. Let $K_r=\{x:T(x)\le r\}$, where $T$ is the
first common radius giving an infinite orbit from $x$. A weight-zero
label $a$ carries physical offset $2P(a)$ and internal offset $I(a)$.
In [chart $i$](../../TDCSG/Walls/StarModel.lean) the physical endpoint is
$\operatorname{dir}(i)(x+1)-1+2P(a)$, with $\operatorname{dir}(i)$
the multiplier of the indexed rotation. The chart records $I(a)$
when this endpoint belongs to the orbit of the seed $x$.
Fix $r>R$. For finite occupied and vacant sets $A,B$ of such labels,
$0\in A$, write $W(A)=\bigcap_{a\in A}(K_r-2P(a))$. The fraction of
occupied anchors with these prescribed sites tends to

$$
\frac{|W(A)\setminus\bigcup_{b\in B}W(A\cup\{b\})|}{|K_r|}.
$$

Bars here denote planar area. Only the anchor must lie inside the
internal crop. Convergence is uniform over crop centres, the five
charts and all seeds in $K_r$ at fixed radius and pattern.
[Uniform frequency theorem](walls-patch-frequency.md) ·
[Related density formula for regular model sets](https://arxiv.org/pdf/math-ph/0302049#page=4)

For occupancy alone, positivity is equivalent to placement at a
strictly smaller radius. For the ordered pair with
internal offset $-5$, the physical displacement is $-10$. For
$4\le r<5$ its acceptance body is the intersection of closed disks
of radius $r$ about $1$ and $9$. At four this is the singleton
$\{5\}$. The pair occurs just once in chart zero from seed five.
Across all eligible charts at four its presence is
[equivalent to membership in that orbit](../../scripts/plates/CorrelationPlate.lean).
Its frequency is zero in every eligible chart at four and positive above four.
More generally, the **support** of calibrated pair frequencies
determines the radius above $R$, even though the whole collection of
limiting finite-pattern frequencies cannot distinguish the exceptional
chart from a repetitive one there.
[Marker and comparison tests](../../scripts/walls/PatchFrequency.lean)

A registered comparison retains more. Fix $R<a\le s\le r\le b$ and
eligible $x,y$ at $r,s$ respectively. On any sufficiently large internal
disk of radius $N$, match every site of source chart $i$ to within
$\varepsilon$ of chart zero of $y$ translated by a common $u$.
If $2(r+s+2)\varepsilon<\sqrt5$, then a weight-zero label $l$ gives
exact inclusion after correcting the shift to $I(l)$, with

$$
|I(l)-u|\le\varepsilon,\qquad
r-s+|\operatorname{endpoint}(x,i,l)-y|\le C(a,b)/N.
$$

The [crop bound](walls-chart-margin.md) gives existence of $C(a,b)$
for this direction of matching. For two rows with equal physical offsets the reverse
inclusion is automatic because the windows are nested.
At four, for $\delta=1/(1000N^2)$ and $N\ge1$, every $|x|\le\delta$
and $4+\delta\le r\le4+2\delta$ gives the same five origin-centred
crops as zero at four. The optimal rate is unsettled. For a common
observation radius and a motion radius strictly above both seed
thresholds, one fixed translation working on arbitrarily large balls
detects a strict motion of the indexed slope. A fresh translation per
crop can match every crop exactly even when no slope works.
[`motion_iff` and `varying_shift`](../../scripts/walls/ChartMargin.lean)

## A joint occupation bit

The same intersection geometry has a different role in the area model.
In a finite direct sum of $L^2(\mathbb C)$ sectors, one per radius
$r_i>R$, the single-site occupation profile of a logical basis state
is a sum of convolutions of its sector densities with window indicators.
Assume an isometric encoding, equal single-site probabilities for the
basis states on all weight-zero labels, and pairwise disjoint compact
essential supports of their densities within each sector. Then the
number of logical basis states is at most the sector count. The upper
bound allows repeated radii. Distinct radii attain it with scalar
compression on the entire logical space.
[Separated capacity](physics-sector-bound.md)

Indeed at a norm maximum $z$ of the common profile support, choose
a sector representing $z=w+x$ for each letter, with window point $w$
and density offset $x$ in the corresponding essential supports.
Two letters choosing the same sector with offsets $x,y$ put both
$z\pm(y-x)$ in the support. Maximality forces $x=y$, violating
separation. Equal diagonal probabilities alone admit two orthogonal
states in one sector with identical densities. Full scalar compression
with arbitrary overlapping supports remains open.

For **distinct** radii, keeping both sites and varying their midpoint
$y$ integrates a translated density over a lens. At physical sites
$y-p,y+p$ the reading is

$$
\sum_i\int_{\{x:x-p,x+p\in K_{r_i}\}} f_i(y-x)\,dx .
$$

Replacing $K_r$ by the closure of $\{T<r\}$ removes at most finitely
many points and preserves the integral. In the largest sector carrying
signal, let $a$ be the maximum norm in that closure. Then every lens
point satisfies $|x|^2\le a^2-|p|^2$, by adding the squared distances.
Approaching diameter $2a$ from within the window excludes all smaller
sectors and shrinks the lens to a point. This
[geometric argument](../../TDCSG/Physics/LensProjectorGeometry.lean)
also explains the two different roles of the midpoint. The area of
a pair window controls its frequency. Varying $y$ probes a density
against that window at every translation.

[The complete family of two-site readings](../../TDCSG/Physics/LensProjectorRead.lean)
determines integrable complex sector densities up to null sets, even
with any prescribed lower bound on internal separation and with both
sites outside an erased set leaving arbitrarily large holes.

For any isometric qubit encoder, there is a fixed orthonormal pair
$v,w$ such that for every $\varepsilon>0$ and separation requirement
one can choose a displacement, then for each allowed erasure choose
a base site, with joint hit probabilities $J_v>0$ and
$J_w<\varepsilon J_v$. With equal priors this gives posterior confidence
$J_v/(J_v+J_w)>1/(1+\varepsilon)$. A copied joint bit can obstruct
every isometric syndrome decoder. These are statements about a
[specified measurement and channel](physics-lens-projector.md).
Compare [Croke et al. on confidence given an outcome](https://arxiv.org/pdf/quant-ph/0604026#page=1).

Two quantifiers matter. A different prescribed basis may be blind
at every pair. At any two fixed distinct above-critical radii, for
every $\delta>0$ there exists a code correcting each single-site bit
with **every** joint hit probability below $\delta$ on **every** unit
input. The confidence supremum is still one for a suitable pair.
[`blind_basis` and `no_uniform_floor`](../../scripts/physics/LensProjector.lean)

## When a permutation forgets the available phases

A different loss of information occurs with a finite register of
labelled sites. Each generator turns one cycle of length $m$, applying
a common phase $z$ with $z^m=-1$ there and phase one elsewhere.
Assume the generated permutations give the entire symmetric group.
A diagonal row is an attained phase row over the identity permutation.
Let $B$ be the subgroup generated by ratios of entries within such rows.

For a proposed permutation $p$ and phase row $s$, change site phases by
$d_i\ne0$ and put $u_i=s_i d_i/d_{p(i)}$. Choose $d$ so that the
twisted generator ratios generate $B$. Such a choice exists on at least
five sites, or if some even cycle has a fixed site. Given that
normalization, [`reach_iff_phaseTable`](../../TDCSG/Physics/PhaseFibre.lean)
tests attainability in every size. All $u_i/u_j$ must lie in $B$, and
$(\operatorname{sgn}p,\prod_j s_j,u_i)$ must lie in the subgroup
generated by the corresponding triples of the turns. On a nonempty
register one site suffices for the triple once the ratios are checked.

Consider $(0123),(0124)$ with active phase $z=e^{-\pi i/4}$. Replace
the second permutation by $(0421)$, retaining $z$. Both position
groups are $S_5$ and both admit a multiplicative choice of lifts. The
diagonal rows of product one use respectively $\langle z^4\rangle$
and $\langle z^2\rangle$, and exhaust the diagonal fibres. Thus there
are $2^4=16$ and $4^4=256$ rows by choosing four entries freely.
These counts are written consequences of the
[checked classifications and separating word](../../scripts/physics/PhaseFibre.lean).
Reversing the position alone differs from inverting the turn, which
would also invert the phase. These [registered examples](physics-phase-fibre.md)
require a separate geometric realization before use as disk motions.

## Uniform error for masks and words

The stride decoder needs separated sampled nodes. A different inverse
estimate survives arbitrarily close translations. Let $A$ have $m\ge1$
distinct points of the discrete plane, with complex weights $w_a$. For
summable $c$, suppose $\sum_z|c(z)|\le M$ and
$|\sum_{a\in A}w_a c(z-a)|\le\varepsilon$ at every $z$. Then for every
$a\in A$ and $x$,

$$
 |w_a|\,|c(x)|^p\le K_m\varepsilon M^{p-1},
 \qquad p=2^{m-1},\quad K_m=2^{\max(m-2,0)}4^{\max(p-2,0)}.
$$

[`MaskPower.bound`](../../TDCSG/Walls/MaskPowerBound.lean) uses pointwise
control on the whole plane and a mass bound. Two taps have sharp
exponent two and constant one. Normalized finite differences exclude
every natural exponent below $m$ in general. The gap for $m\ge3$
remains open. For a summable mixture of **distinct translated fivefold
charts** at radii above $R$, the boundary jump argument gives
$|c_i|^2\le2M\varepsilon$ whenever chart $i$ has radius at least the
fivefold necklace radius, provided the whole occupation sum has
uniform magnitude at most $\varepsilon$.
[Mask proof and chart hypotheses](walls-mask-power.md) ·
[Sharpness controls](../../scripts/walls/MaskPower.lean)

For hard disk motion it is the input that moves. Write
$N=\operatorname{lcm}(m,n)\ge3$ for the two orders. Assume the seed
is an algebraic integer in $\mathbb Q(\zeta_N)$ with all conjugates
bounded by $H$. For a nonnegative radius $r$, suppose $r^2$ is
nonintegral over $\mathbb Z$ and $Qr^2$ is an algebraic integer of
that field with conjugates bounded by $P$, for integers $Q\ge2$, $P\ge0$.
Use separate data for the other radius $s$. Put

$$
g_r(L)=\big[Q(2r+1)(P+Q(H+2L+1)^2)^{\varphi(N)/2-1}\big]^{-1},
$$

where $\varphi(N)$ denotes Euler's totient. If the seed displacement
plus the larger of the two absolute radius changes is strictly below
$\min(g_r(L),g_s(L))$, all signed physical words through length $L$
retain their decisions, including skipped letters. Distinct endpoints
stay distinct, though equal ones can split when the seed moves.
The [conjugate norm argument](critical-word-margin.md) also protects
accepted all-active spellings at equal orders. Here length counts
letters with multiplicity.

At order seven, start from zero with both radii $B=1.623576155884372$.
Perturbations strictly below $1/(2\cdot10^{88}(L+1)^4)$ retain
more than $L$ orbit points. This supplies no positive margin valid at
every depth. [A separate transcendence test](../../scripts/critical-radius/WordMargin.lean)
requires a fixed cyclotomic integer seed with conjugate bound $H$ and
unbounded orbit sizes at common radii below a candidate $r$. If, for
every natural $e$ and every $C>0$, there are $L\in\mathbb N$ and
$0\le t<r$ with orbit size at most $L$ and
$C(r^2-t^2)(H+2L+1)^e<1$, then $r$ is transcendental. At $B$ the
first hypothesis holds and the second fails. Equality of $B$ with the first radius remains open.

For any motion radius strictly above $B$, the
[sevenfold scale experiment](../../scripts/continuation/MahlerPoles.lean) realizes
strict endpoints $c^{5\cdot7^j}(1-u)$ with fixed slope $u$ and an
algebraic contraction $c$. Their normalized distances sum to
$S_{X^5}(|c|)$, which is transcendental. Here $u$ is a primitive
seventh root of unity. The motion supplies $c$.
The observer selects the levels $5\cdot7^j$. Sampling the analytic
quotient on a progression of frequency indices is a third operation.
The prime-base criterion controls this last choice independently of
word length and geometric clearance.

## What remains to distinguish

The proofs isolate three questions with different data requirements.

1. **Arithmetic dimension.** With a fixed base and degree, how many
   samples are necessary for rational weights? The alternating witnesses
   vary the base. Ordinary real dimension counting alone cannot prove a
   rational lower bound.
2. **Resource costs.** For a fixed encoder and a prescribed positive
   hit probability, how high can confidence rise? The small-hit
   construction varies the encoder, and the shrinking lens can discard
   almost all the mass.
3. **Symbolic reconstruction.** What finite observation distinguishes
   a rare contact from an empty pattern? A frequency limit can erase
   the only witness. A fixed registration permits exclusion of false
   alignments but presently yields no optimal crop exponent.

## Verification

The [independent review](referee-report-correlation-synthesis.md)
covers the [library results](correlation-synthesis-roots.txt) and
[downstream checks](correlation-synthesis-scripts.txt).
Two of the checks connect the experiments directly.
For an anchored occupied pattern that fits at $s<r$, with $r$ above
the first fivefold threshold,
[`placement_lower_bound`](../../scripts/reviews/ChartPatchReview.lean) gives
the lower bound $((r-s)/(r+1))^2$ for its window fraction.
For a pair with a weight-zero offset,
[`uniform_pair_read`](../../scripts/reviews/CorrelationSynthesisReview.lean)
identifies the limiting pair frequency with a two-site reading for
the uniform distribution on the anchor window. This calibration
fixes the distribution. A freely chosen encoder need not have it.

The stride declarations are in
`TDCSG.Continuation.Mahler.Poles.Stride`. Both scripts import `TDCSG`.
The first checks good and bad strides, the rank bound and sharpness.
The second proves the node gap and uniform interpolation error.
The guide links each specialist theorem or control at its use.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/continuation/CorrelationSynthesis.lean
caffeinate -i lake env lean scripts/continuation/CorrelationPrecision.lean
~~~
