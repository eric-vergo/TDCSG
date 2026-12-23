# Independent review of prime cuts, signed clocks and the cotangent spectrum

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

One odd polygon carries three different kinds of data. The
[clock](physics-spin-clock.md) prepares a law at every real time.
The [Fourier tensor](physics-prime-tensor.md) can give the same
spectral data for several labelings of that law. The
[cotangent expansion](holonomy-cotangent-spectrum.md) uses the
labels to apply a supplied character. It passes to imaginary time
by analytic continuation. None of the proofs identifies a disk
operator having L-function zeros for its spectrum.

## Where the three constructions meet

With $\zeta=e^{2\pi i/N}$ and the clock's positive analysis sign,
the nonconstant modes are $\epsilon e^{i\pi t(1-2k/N)}$.
The tensor uses the opposite sign. Its bands for real $t$ are
$$
 F_k=\epsilon e^{-i\pi t}(e^{2\pi i t/N})^k,\qquad 1\le k<N.
$$
Thus $c=\epsilon e^{-i\pi t}$ and $b=e^{2\pi i t/N}$ satisfy
$cb^N=\bar c$. At prime $N\ge5$ and nonzero physical gain, the
clock gives an actual instance of the exceptional rank-one cut.
At an integer time $c$ is real and the masses off the distinguished
site coincide. At a noninteger time they are distinct. In particular
at five, time $-5/2$ and gain $1/10$ give $b=-1,c=i/10$, as in
the [pentagon example](physics-blind-spectrum.md). Cyclic order
and arbitrary unit relabeling have different effects on the data.
A character reading needs a specified correspondence of sites.

I checked this implication through the public import for all
prime orders at least five. The calculation requires only nonzero
gain, since the rank statement itself does not use positivity.
Save the block as a Lean client to reproduce the check.

~~~lean
import TDCSG

open Complex TDCSG.Physics.PrimeTensor TDCSG.Continuation.SpinGerm
open scoped Real ComplexConjugate

theorem clockCut {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    (cut (circ (fun i : ZMod p ↦
      ∑ j, ZMod.stdAddChar (j * -i) * site ε t j)) {0, 1}).rank = 1 := by
  apply Geometric.pair (b := conj (phase p t))
    (c := conj (ε * exp (π * I * t))) _ (by omega)
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
  · simp [phase, norm_exp, div_natCast_re]
  · simp [hε, exp_ne_zero]
  · have h : (p : ℂ) ≠ 0 := NeZero.ne _
    rw [← map_pow, phase, ← exp_nat_mul, mul_div_cancel₀ _ h,
      ← map_mul, mul_assoc, ← exp_add, starRingEnd_self_apply,
      map_mul, conj_ofReal, ← exp_conj]
    simp only [map_mul, map_add, map_neg, map_ofNat, conj_ofReal, conj_I]
    ring_nf
  · intro k hk
    simp only [mul_one]
    rw [TDCSG.Continuation.SpinGerm.fourier, mode_neg, mode_eq ε _ hk,
      map_mul, map_pow]

#print axioms clockCut
~~~

## Prime cuts and exact readings

The formal [cut rank](../../TDCSG/Physics/PrimeTensorCut.lean)
is the rank of the complementary rows against the chosen columns.
Its nullity counts vectors and their images supported on the same
side. One nonzero band ensures a nonzero cross entry at every
proper nonempty cut at prime order. These facts are essential in
the minimum-side argument. The [equivalence](../../TDCSG/Physics/PrimeTensor.lean)
requires both sides to have at least two indices and prime order
at least five. The zero matrix has no cut. A constant nonzero
matrix gives every eligible cut. At three the remaining graph
after pivoting is a singleton, even for a geometric list.

I checked all 810 five- and seven-site lists in the
[client](../../scripts/physics/PrimeTensor.lean) by eliminating columns
of each candidate cross block with a nonzero pivot, without
division. Translation lets the smaller side contain zero.
I obtained 14 and 20 lists with cuts respectively, all admitting
pairs. The nine-site list has a cut but no pair. Thus neither
sparsity of bands nor vanishing of all cross entries explains the
composite example.

**Converse.** The [formal irreducibility test](../../TDCSG/Physics/PrimeTensorPolynomial.lean)
uses connected bidirectional support. The pivot instead has
directed support. In the written argument the inverse entry
from $i$ to $j$ has a nonzero monomial from a shortest path.
On that vertex set there is only one ordering by the distances
from $i$. This prevents cancellation even with complex weights.
The two-index cofactor product then identifies one cofactor
up to a scalar and complex conjugation. Differentiation must
precede setting all variables equal. A proper nonempty mass
level has nonzero Fourier sum at each nonzero prime frequency,
so both resolvents are dense away from finitely many exceptional
parameters. The [formal final step](../../TDCSG/Physics/PrimeTensorInverse.lean)
uses the resulting oriented products and nonzero ratios.
The cofactor argument and the optical compression are written proofs.

**Fixed lists.** A determinant difference on the normalized
hyperplane determines all coefficients by induction on coordinate
faces. For the eigenvalue test the resultant uses the occupied
degree, removing the automatic zero roots. For a nonuniform law
homogenization preserves irreducibility since some top-degree minor
survives, and dehomogenization in the zero Fourier coordinate
preserves it by monicity in the eigenvalue. A uniform law has
linear roots $d_j$. A single occupied site has the constant
root one, distinct as a polynomial from any $d_j$.

I checked the quantifier over arbitrary real weights. The square
roots of distinct primes other than $p$ remain linearly independent
over the prime cyclotomic field. Any quadratic subfield shared with
the multiquadratic field would have to ramify at $p$, excluded by
the square classes. The products with the $p-1$ independent prime
exponents are rationally independent. Lindemann–Weierstrass applied
to sums of exponents makes the exponential coordinates jointly
algebraically independent. A nonzero relation repeated on $h+1$
blocks would lose one transcendence degree per block, more than the
coefficient field can supply. For two normalized real laws $h=2p-2$.
This reasoning allows the laws to depend on the entire reading list.

For a competitor on at most $q$ algebraic planar sites up to rigid
motion, the extra rational dimension is $m\le(q-1)^2$. At each
discarded block the new coefficient row pairs nontrivially with the
column $(1,v_1,\ldots,v_m)^T$, unlike all earlier witness rows.
A minor with nonzero slope in the new square root therefore survives.
The independent witness rows annihilate that column, bounding the
loss by $m$ even for a competitor chosen after seeing the list.

For persistence under extracting roots of the exponential variables,
a nontrivial coordinate action on the factors is fixed-point free
because the permutation group is abelian and transitive. Specializing
that coordinate to zero forces repeated roots. Erasing just the
corresponding directed band and retaining the others at one gives
a simple Perron root on three or more occupied sites, or a simple
root for two unequal weights. In the uniform and equal-pair cases
a phase twist need not initially preserve Hermitian symmetry.
At zero intensity a unit eigenvector with eigenvalue one exhausts
the squared Frobenius norm. This forces an orthogonal projection,
so the phases are diagonal ratios. For the equal pair the additional
twists force collinearity. The two-number-state probe then gives
$E z^4\le(E z^2)^2$ in centred real coordinates. Equality forces
the equal pair. For the uniform case the vacuum bound similarly
fixes unit radii, and the geometric sum at a mass of $1/p$
exhausts its squared expectation.

For unrestricted real coordinates the generic count uses at most
$p+3q-5$ real parameters. At a zero of multiplicity $k$ in a reading,
the derivative of order $k-1$ has nonzero derivative there. Each
fixed multiplicity tuple consequently gives local graphs over the
parameters. A countable cover suffices, so their images have measure
zero in $p+3q-4$ reading coordinates. Both planar tests require at
least two occupied prime sites. These are written sufficiency results.
Optimality, rounding tolerances and an implementation for arbitrary
real inputs remain open.

## Signed transport and the dimension bound

Each active clockwise step uses the half-angle $s=e^{-\pi i/N}$.
Iterating the pinned all-negative recurrence closes precisely when
$(-s)^N=1$. The [bundle proof](../../TDCSG/Physics/SpinClockTransport.lean)
includes inverse steps and the closed rim. Distinct geometric labels
require a noncentral seed. The sign acts on the centred array, with
a uniform background added after evolution.

The [preparation predicate](../../TDCSG/Physics/SpinClock.lean)
quantifies over one fixed frequency list, unit vector and collection
of positive semidefinite effects summing to the identity, before
quantifying over real time and labels. Its covariance uses a
commuting diagonal unitary. For $N=2M+1\ge3$, $0<2M|\epsilon|\le1$,
the least dimension is $\lceil2\sqrt M\rceil$. The balanced array
has no idle coordinates. For edge $i$ the positive gap $2i+1$
corresponds to $k=M-i$. The two positive outer-product weights
remain nonnegative at both endpoint gains. The degree factors
cancel in the cross terms and give identity on summing the diagonal
contributions over outcomes. This verifies a single preparation
for the continuum of real times.

For the lower bound, $N-1$ distinct ratios across opposite colors
are necessary because raising each to the $N$th power gives $-1$.
The [finite tests](../../TDCSG/Physics/SpinClockBound.lean) use
$N+d^2$ successive ticks at one site or $d^2+1$ across all sites.
Aliasing or repeated energy levels cannot create more ratios.
The mixed trace proof does not need positivity of the input.
Changing from a general fixed Hamiltonian to an energy basis and
extending equality on an interval by the identity theorem are
mathematical reductions outside the Lean predicate.

I also checked the written tolerance. The derivative at a
nonconstant target root has modulus
$N|\lambda-1|/|\lambda+1|\ge N\sin(\pi/(2N))\ge1$.
Repeated shift factors can amplify error by at most two each.
At the proposed tolerance the selected edges are distinct,
and their $N$th powers are antipodal to within $1/d$.
An odd simple cycle would place a unit vector within one of its
negative, impossible. For the exact suspended sequence, irrationality
of $\alpha$ makes $e^{i\pi(\alpha-1)}$ of infinite order. Exponent
parity on each multiplicative orbit replaces the half-plane coloring.
Lean proves the signed fivefold pullback. Its minimum dimension
requires this separate written argument.

As a numerical check I generated all odd gaps between the two sets
of frequencies, retained those below $N$, assembled the full complex
effect matrices and evaluated their quadratic forms. For every odd
order 3 through 33, all labels, gains $(-1,0.314159,1)/(N-1)$
and times $-9.37,-1,0,1/8,\sqrt2,1,9.7$, the 6,048 results agreed
with direct Fourier synthesis within $1.1\cdot10^{-15}$.

## Ordered sums, signs and analytic inputs

At $t=-iu$ the normalized reading uses the **negative** Gauss
exponent and the inverse character in the exponential series.
The paired rational expansion uses the original character.
The zero class vanishes. For $0\le n<NM$ pairing covers offsets
$-M,\ldots,M-1$ in each nonzero residue. The omitted positive
block costs at most $1/M$. For a final partial block of length
$r<N$ the additional bound is $2r/(NM)$. This justifies all
natural cutoffs. At odd parity the progression $n\equiv1\bmod N$
precludes absolute convergence.

The [thermal estimate](../../TDCSG/Continuation/CotangentSpectrumMellin.lean)
dominates ordered truncations before integration. It gives convergence
of the ordinary Dirichlet sums to the defining Mellin quotient on
$\Re s>0$, where the gamma factor is nonzero. For the
[rational estimate](../../TDCSG/Continuation/CotangentSpectrumRational.lean)
the unscaled pair bound is $8N/(1+u)$. The weighted bound is
integrable on the common strip $0<\Re s<1$. Absolute integration
term by term would fail there even for the even kernel. The beta
substitution uses $s+1$ for even parity and $s$ for odd parity,
giving $1/(2\cos(\pi s/2))$ and $-i/(2\sin(\pi s/2))$ respectively.
The two analytic expressions in the written gluing proof agree on
the overlap, including the factor $2i$ when solving the odd identity
for the reflected L-function.

I repeated the five-site checks at $u=1/4,1,4$. Cotangent and
exponential readings agreed within $7\cdot10^{-17}$, and the
20,001-term rational errors were at most $7.12\cdot10^{-6}$ for
the quartic and $3.19\cdot10^{-9}$ for its square. I also tested
both five-site characters, the odd characters at three and four,
the even quadratic at eight, and the product of the odd character
at three with the quartic at five. At each $u=0.07,0.25,2.1,17$
and $M=1,2,4,17,48$ I checked the finite block identity and every
remainder length. The largest identity discrepancy was below
$1.7\cdot10^{-15}$.

For an independent Mellin check take $s=0.57+0.41i$. With
$u=e^x$, sum $e^{sx}R_\chi(e^x)/32$ at $x=k/32$,
$-2560\le k\le192$. Evaluate the thermal series by a single period,
subtracting one from each exponential in the numerator before
summing. Evaluate the L-values separately by 24 complete periods
and the Euler–Maclaurin tail in each class through the $B_8$ term.
For gamma use the recurrence and Stirling expansion at $s+24$
through the inverse seventh power. Both evaluations agreed with
the quadrature within $1.2\cdot10^{-15}$ on these six inputs.
For the quartic the integral was about $-0.101529-0.359013i$.
Reversing the Gauss exponent changes it by about $0.746187$.
These are floating-point controls without rigorous rounding bounds.

## Replay and dependencies

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/physics/PrimeTensor.lean
caffeinate -i lake env lean --run scripts/physics/SpinClock.lean
caffeinate -i lake env lean scripts/continuation/CotangentSpectrum.lean
~~~

The library and all 23 example modules built in 11,230 jobs.
The 20 unused-tactic warnings came from CriticalRadius/Eight
and CriticalRadius/Twelve. The suite passed all 4,654 self-tests,
and all 16 animations passed with no labels closer than three
pixels. All three scripts passed, including the sweep of 131,328
clock edges. I found no proof placeholders, native decision
shortcuts or new axioms in the reviewed sources. Fresh clients
used the
[umbrella](../../TDCSG.lean), [Physics](../../TDCSG/Physics.lean)
and [Continuation](../../TDCSG/Continuation.lean) separately.
I ran both `#check` and `#print axioms` on every public root through
both relevant imports. Additional examples included a zero and
a constant matrix at seven, endpoint preparation at three and
eleven, rejection of a four-dimensional clock at eleven even
at gain $1/100$, the odd primitive character at three evaluated
at $s=1/2$, its trivial zero at $-1$ from the entire equation,
and exclusion of the principal character at twelve.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := ["TDCSG.Physics.PrimeTensor", "TDCSG.Physics.SpinClock",
    "TDCSG.Continuation.CotangentSpectrum"].any (m.toString.startsWith ·)
~~~

| Family | Modules | Theorems | Definitions | Other | Total |
|---|---:|---:|---:|---:|---:|
| PrimeTensor | 5 | 19 | 4 | 0 | 23 |
| SpinClock | 5 | 75 | 31 | 3 | 109 |
| CotangentSpectrum | 5 | 42 | 9 | 0 | 51 |

The other roots are the design type, constructor and recursor.
All 183 public names matched their exported kinds. The default
Lean 4.36.0 kernel accepted the 455,066,714-byte format 3.1.0
export from an empty environment. It contains 48,786 distinct
theorems, 11,852 definitions, 1,065 inductive types, 1,171
constructors, 1,067 recursors and two opaque declarations.

**Independence check.** I repeated the export and replay using
only the following three roots under `TDCSG.Continuation.CotangentSpectrum`.

~~~sh
p=TDCSG.Continuation.CotangentSpectrum
d=$(mktemp -d .lake/ordinary.XXXXXXXX)
caffeinate -i lake env leanexport TDCSG -- \
  "$p.ordinary_dirichlet_limit" "$p.functional_equation_even_ordinary" \
  "$p.functional_equation_odd_ordinary" > "$d/ordinary.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/ordinary.ndjson"
~~~

The 355,152,806-byte export passed with 40,732 distinct theorems.
Its decoded declarations include neither the Jacobi theta
transformations nor the Hurwitz, Dirichlet L-function or abstract
functional equation machinery. The direct proof needs the
cotangent expansion, beta and gamma identities and the finite
Gauss transform. The larger [comparison](../../TDCSG/Continuation/CotangentSpectrumEquation.lean)
uses the differentiability of Mathlib's L-function and agreement
with the absolutely convergent Dirichlet series. Its dependencies
include Jacobi theta transformations and the even and odd Hurwitz
kernel equations. No completed Dirichlet functional equation
or L-function nonvanishing theorem occurs in either export.

I also compiled the downstream `clockCut` block above on its own.
The kernel accepted its separate 116,078,090-byte export.

The exports and client checks used only `propext`, `Classical.choice`
and `Quot.sound`. I checked the affected internal links and heading
anchors, parsed all eleven role files and verified that the portable
goal was unchanged. I did not audit external links or formalize
the written sampling, optical or stability arguments.
