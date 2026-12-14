# Independent review of signed cut recovery and analytic clocks

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The signed cut recovers two multisets under the separation and
sparsity assumptions. The unsigned analytic clock admits exactly five
normalized multiplicative tables for nonnegative mixtures. For the
second result, the **weights matter even at an allowed size**.
The classification of sizes also follows from an existing theorem
on stabilizers. Both families passed the public import and kernel
checks below.

## From signed records to two multisets

1. In [the selected records](physics-marked-returns.md#one-record-three-measurements)
   the source winding is $i$ and its Lean index is $i-1$.
   The lifted rotation and the short reference differ by $i$
   whole turns, giving $(-1)^i$ even if both paths are reversed.
   At odd steps the coordinate exchange reverses the upper-side
   test in physical coordinates. Each edge contributes its source
   sign and side count, including the closing edge. Two edges
   make one physical period. The matrix
   [`changed`](../../TDCSG/Physics/SpinMultisetExamples.lean)
   adds the signed change only at the reflected column.
   Literal counts use $-1,0,1$ for those changes. A coherent spin
   measurement and the geometric identification of the records
   are separate from this matrix algebra.
2. I checked the [pair elimination](physics-spin-multiset.md#the-determinant-in-two-running-sums)
   by adding a total-sum variable with coefficient one in its
   defining equation. Subtracting multiples of this equation
   replaces the full sum in each shallow row. This explains
   the pivot's $b-1$ in place of $1+b$. The deep row uses
   $1+g$ unchanged. The first running coordinate switches from
   $-dP$ to $d(P+x)$, giving the positive lower-left entry
   $2z\sigma$ in [`pair_apply`](../../TDCSG/Physics/SpinMultiset.lean).
   Every pivot divides both updated coordinates and multiplies
   the determinant by that same factor. The remaining equation
   at even size is $Q-P=0$. At odd size, eliminating the middle
   bin gives $(1-ez)Q-(1+cz)P=0$ after clearing its pivot.
   The sign $\ell=(-1)^{m+1}$ converts the first coordinate back
   to $-P$ in both cases. The argument works near zero and
   determines a polynomial identity.
3. The transfer product in [`half`](../../TDCSG/Physics/SpinMultisetRecovery.lean)
   acts on the outer block first. At $z=\pm X$ the scalar shifts
   both involve $X^2$. They commute within either block when
   $bg=0$ on each pair. In the logarithm of the product at
   opposite signs, the two half-step terms at degree $2p$ sum
   to $-T_p/p$. Differentiating one of the $2p$ row weights
   gives the same raw prefix $L_p$ at each position by cyclicity.
   Thus the marked part is $-2L_p$, with no centering. Log and
   exponential are inverse at each truncation over the reals.
   This step and identification of the full determinant are written
   proofs. Lean's `physical_iff` starts from the polynomial
   coefficients, with fixed endpoint and block sizes, nonzero
   $\sigma$, characteristic zero and an integral domain. At the
   first unresolved order the two components separate the changes
   in the elementary symmetric functions with nonzero factors
   $2(-\sigma)^p$ and $2p(-\sigma)^p$. Zeros are restored from
   the sizes. For literal changes, the first two power sums give
   the difference and sum of the two sign counts, even without a
   sparsity bound of two.
4. Perturbing the constant term with disjoint real root intervals
   gives the stated sharpness for $k\ge1$. At odd size and full
   shallow cut, noncentral changes contribute in pairs to $T_1$
   and once to $L_1$, leaving the central square in $T_1-2L_1$.
   In the adaptive search the two remaining subintervals have
   independent adversaries. In the lower bound each cut splits at
   most one of the prescribed occupied blocks. Both arguments count
   cuts given sufficiently many periods.

### Exact controls

I recomputed every row of the [five-bin table](physics-spin-multiset.md#reciprocal-pairs-and-orientation)
from full matrix powers. Reciprocal increases at the outer and inner
pairs give second totals $35$ and $3$. A deleted last row kills all
closed paths using the opposite incoming edge. With arbitrary row
weights the ungauged two off-diagonal entries are $2E,-2R$,
independent of the changes. Swapping directions preserves each
numerator. The marked determinant therefore cannot resolve direction.
The ordered test fixes three unsaturated factors of magnitude two,
giving $8\sigma(1+\eta_i)$, including at an interior central loop.
At six bins the two directions of the second pair both give
$(T_2,L_2)=(-4,-3)$ at cut two. The ordered word $(2,5,1,1)$ gives
$-16$ or $-8$. The endpoint pair has a single neighbor at the deep end,
so closed words use both directions equally often.

For an independent integer check, take every vector in
$\{-1,0,1\}^M$ for $1\le M\le6$. Form the full signed matrix directly.
For every $0\le a\le\lfloor M/2\rfloor$, compare the determinant by
fraction-free elimination against the pair product at each integer
$-\lceil M/2\rceil\le z\le\lfloor M/2\rfloor$ and $y=-1,0,2$.
All 78,831 comparisons passed. With independent row weights
$(-1)^{i-1}i$ and $z=-2$ all 2,871 single-pair swaps preserved the
determinant. All 3,834 ordered interior products matched. For the
843 separated profile and cut combinations, group by size, cut
and middle change. Within each group equality of the two multisets
was equivalent to equality of the first two total and prefix pairs.

## From a contracting orbit to a coefficient table

The [finite inverse](../../TDCSG/Continuation/ReturnResolvent.lean)
uses $M=n+1$ and $z^2=-((w-1)/(w+1))^2$. Its natural series near
$z=0$ starts at $w=1$. The observer uses the rational continuation
toward $w=0$. Substituting $w^2$ in the parameter gives exactly the
even doubling map. The [rigidity theorem](../../TDCSG/Physics/ReturnClock.lean)
assumes one fixed gain and offset, two positive contracting bases
and eventual exact equality to a real analytic germ with value zero
and derivative one. The limit and the first nonzero term force
$A=B/4=1/d$ and $t=w^{2a}$. At a midpoint $d=2$. Otherwise the
residual after the linear term is
$v^{M-a}(1-v^{2a})/(1+v^M)$ with $v=w^2$. Its nonzero order
forces $a\mid M$. The identity theorem yields germ equality.
At $M=4,a=2,w=1/2$ the base is $1/16$ and the germ is
$x/(1+x^2)$. At $M=5,a=2$ no such normalized germ works.

For [nonnegative mixtures](physics-return-clock.md#nonnegative-mixtures),
the lowest occupied exponent $a_0$ cannot cancel. The denominator
leaves all coefficients below $M$ unchanged. Analyticity after
powering by $a_0$ forces every occupied exponent, including $M-a_0$,
to be divisible by $a_0$. At $q=M/a_0$, complete multiplicativity
and sign reversal force zero at two and even $q$. The congruence
$p(q+q/p+1)\equiv p\pmod{2q}$ kills every odd prime dividing $q$.
Finite order forces unit values to be signs. Thus each lower-half
unit must have coefficient one and each other lower-half residue
zero. At $q=3$ the lower-half units alone form a subgroup, but the
unit indicator with signs fails sign reversal. At $q=10,12$ weights
$1,2$ on the indicated pair fail the square test at $3,5$ respectively.

I verified the [Fourier bound](physics-return-clock.md#global-size-bound).
All $m=\varphi(N)$ unit frequencies have modulus $|F(1)|$,
so Parseval bounds it by $\sqrt N$. The signed imaginary parts
add with the same sign. The sum of squared sines is
$m/2-\mu(q)$ because each unit modulo even $q$ has two lifts.
For $N>60$ this implies $m^2/N<6$. The prime-power product leaves
only $4,8,12,16,20,24,28,36,48,60$, contradicting $N>60$.
Lean verifies [the sign reduction and rejection through sixty](../../TDCSG/Physics/ReturnClockMixtures.lean).
The Fourier estimate and mixture reduction are written proofs.

[Gallese, Goodson and Lombardo, Lemmas 3.1.3 and 3.2.1](https://arxiv.org/pdf/2405.20394#page=16)
give the lower-half unit stabilizers, citing
[Gannon, Lemma 5](https://www.numdam.org/item/AIHPA_1996__65_1_15_0.pdf#page=14)
for even sizes. Requiring the stabilizer to fill the lower half
already yields the five sizes for $4\mid N$. At sixty it has only
four of the eight required elements. I checked the Fermat triple
against [Lim, p. 75](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FE2DD880F43EC60E59A5125CB081AAB3/S0027763000003901a.pdf/jacobian_of_a_cyclic_quotient_of_a_fermat_curve.pdf#page=3).
The dimension and fixed field follow from
[Aoki, Theorem 1.6](https://archive.mpim-bonn.mpg.de/id/eprint/1240/1/preprint_1989_82.pdf#page=13).
These external comparisons establish prior context for the arithmetic
classification. I make no priority claim for the Fourier proof.

For each $2\le q\le240$ I checked multiplication on residue pairs
modulo $2q$ for the single cut and the signed unit indicator. The
single cuts pass at $2,4,6$. With even $q$ the indicator adds
$10,12$. At both added sizes I checked all proper-divisor witnesses
and matched the full tables to $\chi_{-4}\chi_5$ and $\chi_{-3}\chi_8$.
For $w=(1/2)^{2^j}$, $0\le j\le3$, I also formed the inverse diagonal
by principal cofactors of $I-z^2 A^2$ in rational arithmetic. For
both pairs the sum of the two readings agreed with the periodic
numerator divided by $1-v^{2q}$. The initial sums appear below.

The selected cuts and analytic model are inputs. The zero-mean
tables can feed the [periodic path theorem](holonomy-periodic-series.md).
They supply no spectral identification of zeros. A next test is
whether bounded errors on the finite matrix readings can distinguish
nearby cut mixtures before the leading signal falls below the error.
For signed records, compare the ordered mark after merging adjacent
bins with the exact directional test above.

## Build and replay

I built the aggregate and examples and ran the test driver under
Lean 4.36.0. The build repeated eight unused-tactic warnings in
`CriticalRadius/Eight.lean` and twelve in `CriticalRadius/Twelve.lean`.
All 4,654 self-tests passed. PILean found zero engine errors in 16
animations and zero label pairs closer than three pixels. These tests
cover the orbit engine and figures. Ten separate downstream examples
checked the new imports.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG TDCSG.Physics.SpinMultisetExamples TDCSG.Physics.DyadicReturnExamples \
  TDCSG.Continuation.ReturnResolventExamples
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test
```

| Defining module | Theorem roots | Definition roots |
| --- | ---: | ---: |
| SpinMultiset | 9 | 3 |
| SpinMultisetRecovery | 3 | 5 |
| SpinMultisetExamples | 7 | 2 |
| ReturnClock | 6 | 3 |
| ReturnClockCoefficients | 14 | 4 |
| ReturnClockMixtures | 3 | 2 |
| Total | 42 | 19 |

All 61 visible roots passed `#check` and `#print axioms`, including
public equation lemmas. Lean's default kernel accepted the combined
export from an empty environment. I found each root by name and
kind among 23,096 distinct theorem and 7,130 definition records.
The printed and exported axiom sets both contained exactly
`propext`, `Classical.choice` and `Quot.sound`.

Follow the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and this selector. Include both kinds in the name list.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.SpinMultiset, `TDCSG.Physics.SpinMultisetRecovery,
    `TDCSG.Physics.SpinMultisetExamples, `TDCSG.Physics.ReturnClock,
    `TDCSG.Physics.ReturnClockCoefficients, `TDCSG.Physics.ReturnClockMixtures].contains m
```

<details>
<summary>Downstream examples</summary>

Save each block separately under `.lake` and run `lake env lean`
on each file under the same environment.

```lean
import TDCSG.Physics

open TDCSG.Physics.SpinMultiset

private def cut (a : Fin 6 → ℤ) (p : ℕ) : ℤ × ℤ :=
  let A := changed a ^ (2 * p)
  (A.trace, A 0 0 + A 1 1)

example : cut ![1,-1,0,0,0,0] 1 = cut 0 1 ∧
    cut ![1,-1,0,0,0,0] 2 = (10,4) ∧ cut 0 2 = (6,2) := by
  decide +kernel

example : cut ![0,1,0,0,0,0] 2 = (-4,-3) ∧ cut ![0,0,0,0,1,0] 2 = (-4,-3) := by
  decide +kernel

example : let A := changed ![0,1,0,0,0,0]
          let B := changed ![0,0,0,0,1,0]
          A 1 4 * A 4 0 * A 0 0 * A 0 1 = -16 ∧
          B 1 4 * B 4 0 * B 0 0 * B 0 1 = -8 := by
  decide +kernel

private lemma few {R : Type} [CommRing R] {u : Multiset R} (h : u.card ≤ 2) :
    Sparse 2 u := by
  classical
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans h

example : ¬ ∀ p, 1 ≤ p → p ≤ 2 →
    (physical (-1) 1 0 0 ({1,-1} : Multiset ℤ) {0}).coeff (2 * p) =
    (physical (-1) 1 0 0 ({0,0} : Multiset ℤ) {0}).coeff (2 * p) := by
  rw [physical_iff _ _ _ _ (by decide) (by simp) (by simp) 2
    (few (by simp)) (few (by simp)) (few (by simp)) (few (by simp))]
  decide
```

```lean
import TDCSG

open TDCSG.Physics.ReturnClock TDCSG.Continuation.ReturnResolvent Filter Topology

example : reading 9 1 (1/2 : ℚ) + reading 9 3 (1/2 : ℚ) = 16388/61681 := by
  rw [reading_eq (by decide) (by norm_num) (by norm_num),
      reading_eq (by decide) (by norm_num) (by norm_num)]
  norm_num [kernel]

example : reading 11 1 (1/2 : ℚ) + reading 11 5 (1/2 : ℚ) = 16388/65281 := by
  rw [reading_eq (by decide) (by norm_num) (by norm_num),
      reading_eq (by decide) (by norm_num) (by norm_num)]
  norm_num [kernel]

example : ¬ (∀ i j, singleCoefficient 10 (i * j) =
    singleCoefficient 10 i * singleCoefficient 10 j) := by
  rw [singleCoefficient_mul_iff (by decide)]
  decide

example : modTwenty (3 * 3) = 1 ∧ modTwentyFour (5 * 5) = 1 ∧
    modTwenty 11 = -1 ∧ modTwentyFour 17 = -1 := by decide

example : ∀ᶠ j in atTop, (1/2 : ℝ) + 2 * ((reading 3 2 (doubling (1/2) j) - 1) / 4)
    = (fun x ↦ x / (1 + x ^ 2)) (doubling (1/16) j) := by
  apply Eventually.of_forall
  intro j
  rw [reading_eq (by decide) (by unfold doubling; positivity) (by unfold doubling; positivity)]
  have he : doubling (1/16) j = (doubling (1/2) j) ^ 4 := by
    unfold doubling
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [he]
  norm_num [kernel, ← pow_mul]
  ring

example {H : ℝ → ℝ} (h : AnalyticAt ℝ H 0) (h₀ : H 0 = 0) (h₁ : deriv H 0 = 1)
    {A B t : ℝ} (ht : t ∈ Set.Ioo 0 1) (hb : B ≠ 0) :
    ¬ ∀ᶠ j in atTop, A + B * ((reading 4 2 (doubling (1/2) j) - 1) / 4)
      = H (doubling t j) := by
  intro he
  obtain ⟨_, _, _, q, _, hq, _⟩ := reading_rigidity (n := 4) (a := 2)
    (by decide) (by decide) (by norm_num [Set.mem_Ioo]) ht hb h h₀ h₁ he
  omega
```

</details>
