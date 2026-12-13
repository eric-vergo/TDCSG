# Can the fivefold return supply a Hilbert–Pólya operator?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The natural self-adjoint operator fails the spectral test.** Its spectrum
is exactly $[-1,1]$. Unwrapping into half-integer Fourier frequencies gives
too few levels. A separate test on the orbit lengths also fails for every
single rescaled integer clock. These results concern specific operators and
clocks. They leave open other constructions on the same geometry.

In the [Hilbert–Pólya proposal](https://arxiv.org/pdf/1104.1850#page=2),
the target is a self-adjoint operator whose eigenvalues encode the nontrivial
zeta zeros. Two necessary checks for a direct identification are the scale
of the ordinates and their count with multiplicities. The
[Riemann–von Mangoldt formula](https://mathworld.wolfram.com/Riemann-vonMangoldtFormula.html)
gives $N(T)\sim T\log T/(2\pi)$ for positive ordinates up to $T$, without
assuming RH. This formula is an external comparison. The Lean results below
are independent of any theorem about zeta zeros.

## The return with its spin sign

Use $\alpha=1/\varphi=\varphi-1$, $0\le x<1$, and write $\{y\}$ for
fractional part. The physical input is the phase of the actual return word
in [SpinHolonomy](../../TDCSG/Physics/SpinHolonomy.lean). For $N$ returns
the weighted pullback is

$$
 U_N f(x)=(-1)^{N-\lfloor x+N\alpha\rfloor} f(\{x+N\alpha\}).
$$

For one step the weight is $-1$ before the wrap and $+1$ at and after
$x=1-\alpha$. Set $G(x)=e^{\pi i x}$ and $w=e^{\pi i(\alpha-1)}$.
For any periodic $f$, the two floor-dependent signs cancel exactly,

$$
 U_N(Gf)(x)=G(x)w^N f(x+N\alpha).
$$

[**SpectralSpin**](../../TDCSG/Physics/SpectralSpin.lean) proves this
identity pointwise in `gauge_pull`, including the wrap boundary. The sign
matters. Omitting it would give opposite factors on the two branches
after this change of coordinates. Multiplication by $G$ preserves the
interval norm since $|G|=1$. The Lean Hilbert space operator is defined
directly in the periodic coordinates, on $L^2(\mathbb R/\mathbb Z)$ with
normalized Haar measure.

The eigenfunctions in the original coordinate and eigenvalues are

$$
 \psi_k(x)=e^{2\pi i(k+1/2)x},\qquad
 \lambda_k=w e^{2\pi i k\alpha},\qquad k\in\mathbb Z.
$$

1. `mode_exp`, `pull_mode` and `mode_inner` give the formula, the one-step
   equation and the exact interval inner products $\delta_{kl}$.
2. `spin_basis` diagonalizes $U$ in the complete periodic Fourier basis.
   `spin_unitary` checks both inverse identities with its adjoint.
   Irrationality gives dense eigenvalues. Closedness and unitarity then
   give the full unit circle as the spectrum (`spin_spectrum`). The set of
   displayed eigenvalues is countable, even though its closure is the circle.
3. $H=(U+U^*)/2$ is self-adjoint and acts by $\Re\lambda_k$.
   Every $x\in[-1,1]$ occurs in the spectrum by approximating
   $e^{i\arccos x}$ with eigenvalues of $U$. The converse follows from
   self-adjointness and $\|H\|\le1$ (`observable_spectrum`).
   Even an affine rescaling of $H$ remains bounded.

For a finite trace check, take the invariant span of modes $0,\ldots,M-1$.
At zero returns its trace is $M$. At each fixed $n>0$,

$$
 \left|\sum_{k=0}^{M-1}\lambda_k^n\right|
 \le \frac{2}{|e^{2\pi i n\alpha}-1|}.
$$

This is a geometric series with nonzero denominator by irrationality
(`blockTrace_zero`, `blockTrace_bound`). Thus the trace divided by $M$
tends to zero. The bound depends on $n$ and offers no uniform estimate
near rational approximations to $\alpha$. No trace of the infinite
unitary is taken.

## Unwrapped frequencies and cut energies

[**SpectralClock**](../../TDCSG/Physics/SpectralClock.lean) treats the
unbounded alternative at the level of its proposed list of eigenvalues.
For any $d>0$, $b\ge0$, at most $T/d+1$ distinct natural indices satisfy
$d(k+b)\le T$ for $T\ge0$. Eventually this is below $aT\log T$ for
**every** $a>0$ (`level_count`, `level_count_lt_log`). Taking
$b=1/2$, $d=2\pi$ tests the positive frequencies of the antiperiodic
derivative. A fixed multiplicity still gives linear growth. No domain or
self-adjoint extension for an unbounded operator is assumed here.
A different branch choice for a logarithm of $U$ would require separate
justification.

The [wire entropy](physics-entropy.md) comes from a reduced matrix $\rho$,
independently of that return operator. For $c$ directed crossings its
image has dimension $2^c$. On this image $\rho$ acts by $e^{-c\log 2}$,
so its negative logarithm has a **single** energy $c\log 2$
(`support_energy`, `log_energy`). The kernel is excluded. Each phase
$e^{itc\log 2}$ has period $2\pi/\log 2$ (`energy_period`), including
the constant phase for $c=0$. The count bound with $b=0$ and $d=\log 2$
applies only to distinct crossing labels. It says nothing about the
multiplicities of a direct sum over cuts.

## The separate arithmetic test

The [Guinand–Weil explicit formula](https://mathworld.wolfram.com/WeilsExplicitFormula.html)
samples the transformed test function at prime-power lengths
$\pm r\log p$ in the angular-frequency convention. For a proposed
[trace interpretation](https://arxiv.org/abs/math/9811068) that identifies
all these lengths directly with integer word lengths scaled by one real
$s$, already $\log 2=ms$ and $\log 3=ns$ are impossible.
Indeed for coprime $p,q>1$, rationality of $\log p/\log q$ would equate
positive powers of coprime bases. See `log_ratio_irrational` and
`no_prime_clock`. This test concerns the support of the prime terms,
independently of zero spacing. It does not rule out a variable return
time. A further test for such a proposal would be to derive the lengths
and the prime-power weights from the dynamics before fitting any zeros.

[Andrew Sutherland’s verification page](https://math.mit.edu/~drew/erh/)
reports checks of the specified ERH, RH and GRH challenge statements and
explicitly distinguishes those checks from interpretation of the papers.
None of those developments is imported or assumed here.

## Reproduction and controls

Build the two modules with
`lake build TDCSG.Physics.SpectralSpin TDCSG.Physics.SpectralClock`.
Save the following block under `.lake/` and run `lake env lean` on it.
It checks a zero-power trace, distinct and equal Fourier labels, and the
commensurable control $\log 4=2\log 2$. The axiom reports should list
only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import TDCSG.Physics.SpectralSpin
import TDCSG.Physics.SpectralClock
open TDCSG.Physics.Spectral
#print axioms gauge_pull
#print axioms mode_inner
#print axioms spin_spectrum
#print axioms observable_spectrum
#print axioms support_energy
#print axioms energy_period
#print axioms no_prime_clock
#print axioms level_count_lt_log
#print axioms blockTrace_bound
example : blockTrace 0 100 = 100 := by simpa using blockTrace_zero 100
example : (∫ x : ℝ in 0..1, star (mode (-1) x) * mode 0 x) = 0 := by
  simpa [Pi.single_apply] using mode_inner (-1) 0
example : (∫ x : ℝ in 0..1, star (mode 5 x) * mode 5 x) = 1 := by
  simpa using mode_inner 5 5
example : Real.log 4 = (2 : ℤ) * Real.log 2 := by
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
```
