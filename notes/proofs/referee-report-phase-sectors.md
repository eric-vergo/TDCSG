# Referee report on periodic phase sectors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The unit-row rank test, sharp primitive support, analytic product
identity and reduced weights pass independent review. The public
entry point is `TDCSG.Physics.PhaseSector`, also available through
`import TDCSG`. The comparison with Mathlib's meromorphic continuation
uses the separate import `TDCSG.Continuation.PeriodicSeriesComparison`.
[Proof guide](physics-phase-sector.md) ·
[Physics umbrella](../../TDCSG/Physics.lean)

## Mathematical checks

1. The identity row is exactly the input, so a nonzero input anchors
   rank one even when its value at one is zero. An anchored minor
   uses any nonzero column. Proportionality under the product of
   two units forces multiplicativity of the row scalars, and applying
   the inverse makes each scalar invertible. The all-residue table
   contains additional, possibly singular power maps. Its rank-one
   criterion uses the separate hypothesis `a 1 = 1` to identify
   the row scalar with the value at that residue.
   [Rank tests](../../TDCSG/Physics/PhaseSectorRank.lean)
2. The unit action on the stratum of a divisor $d$ of $q$ is transitive.
   Its stabilizer is the kernel of reduction to units modulo $q/d$.
   A nonzero value on the stratum forces the character to descend,
   giving $f\mid q/d$ for primitive conductor $f$. Convolution
   with the primitive character is invertible at positive indices
   because the character takes value one at one. Interpolation on
   the divisors of $q/f$ keeps all terms in the triangular equations.
   The corresponding dilates are periodic and covariant on every
   residue, including zero. The condition $p_0=0$ closes the uniqueness
   argument. Every supported choice gives a block, so these
   coordinates also give its dimension.
   [Primitive support](../../TDCSG/Physics/PhaseSectorBlock.lean)
3. The unrestricted factorization implication lifts a unit modulo $q$
   to a positive representative coprime to every index of the
   proposed polynomial. It then preserves which indices divide a
   positive test integer. The proof accepts a character of any
   positive modulus. Absolute convergence gives the series product
   on $\Re s>1$, and equality there gives coefficient equality by
   Dirichlet-series uniqueness. The entire cleared identity agrees
   with the product off one and evaluates there to the polynomial
   value times the character mean. Using the cleared functions
   preserves information at the pole and when the polynomial cancels it.
   [Products and residues](../../TDCSG/Physics/PhaseSectorSeries.lean)
4. The amplitude at $n$ after applying the inverse unit permutation
   is $a(un)$. Each unit row preserves the residue norm, so the
   squared norm of the full table is $\varphi(q)\|a\|_2^2$.
   Averaging the coefficients against the unit characters extracts
   orthogonal components even on nonunit columns. The surviving
   waves span the column space, giving the rank for zero and nonzero
   inputs. Completeness of the waves, the Gram identity and trace
   one give the squared Schmidt coefficients
   $\|a_\psi\|_2^2/\|a\|_2^2$ for a nonzero readout.
   [Fourier decomposition and weights](../../TDCSG/Physics/PhaseSectorMixture.lean)
5. The marker at one excites every character, including at composite
   period. The signed period-three control $1-2[3\mid n]$ has rank
   one under unit control and fails the all-residue test. Its series
   factors as $(1-2\cdot3^{-s})\zeta(s)$, giving the certified real
   zero $\log 2/\log 3$ strictly between one-half and one. The
   incoming continuation theorem supplies the same zero under the
   separate Mathlib comparison.
   [Controls](../../TDCSG/Physics/PhaseSector.lean) ·
   [Periodic continuation review](referee-report-periodic-series.md)

Saias and Weingartner's Theorem 1(ii) uses the same primitive spaces.
Their Theorem 2 applies with at least two surviving characters and a
nonzero polynomial for each. It gives a linear lower bound for
distinct zeros of each fixed series in a fixed strip in
$1/2<\Re s<1+\eta(a)$. This is an external arithmetic consequence.
The unit superposition and inverse permutation specify the preparation
whose amplitudes are analyzed here. The construction of this
preparation by disk turns and any spectral interpretation of its zeros
remain separate questions.
[Saias and Weingartner, Theorems 1 and 2](https://arxiv.org/pdf/0807.0783)

The periodic continuation supplies an exact product identity to use in
studying zeros of the finite factor. The block dimensions also give
the dimensions available to encode within a character after loss of
the unit register. To compare these experiments across periods, lift a
readout to a multiple period and test whether the normalized weights
agree on the pulled-back unit characters. A quantitative version could
track perturbations that break the smaller period.

## Verification

The aggregate build `GIT_ALLOW_PROTOCOL=file caffeinate -i env
LEAN_NUM_THREADS=2 lake build TDCSG` passed 10,036 jobs. It emitted
the 20 existing unused-tactic warnings in the eightfold and
twelvefold critical-radius files. The PhaseSector sources contain
no proof placeholders, native decision calls, unsafe declarations
or additional axioms. `lake test` passed all 4,654 engine checks.
PILean checked all 16 animations with zero errors and no labels
closer than three pixels.

Each of the five new Lean sources also passed `lake env lean`
individually. The core downstream examples exercise a readout
vanishing at one, rank zero, period one, maximum rank at period
six, the signed control, the cleared identity and residue at one,
and the reduced matrix. The comparison example independently
checks the signed zero using Mathlib's continuation.

Through `import TDCSG` all 59 public declarations, including generated
declarations, passed `#check` and `#print axioms`. Across these checks
and the comparison theorem, the axioms were `propext`,
`Classical.choice` and `Quot.sound`. The import inventory confirms
that the comparison module stays opt-in.

| Defining module under `TDCSG.Physics` | Theorems | Definitions |
| --- | ---: | ---: |
| `PhaseSector` | 4 | 1 |
| `PhaseSectorBlock` | 14 | 3 |
| `PhaseSectorMixture` | 20 | 4 |
| `PhaseSectorRank` | 6 | 3 |
| `PhaseSectorSeries` | 4 | 0 |

The default Lean 4.36.0 kernel accepted the 400,994,446-byte export
from an empty environment. It contains all 59 roots with their
expected declaration kinds, plus their dependency closure. The
closure contains 44,526 theorems, 11,918 definitions, 1,140 inductive
types, 1,243 constructors and 1,142 recursors.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the following selector. Run both `#check` and `#print axioms`
on each public declaration and use `lake env leanchecker --from-export`
on the export rooted at all selected names.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.PhaseSector, `TDCSG.Physics.PhaseSectorBlock,
    `TDCSG.Physics.PhaseSectorMixture, `TDCSG.Physics.PhaseSectorRank,
    `TDCSG.Physics.PhaseSectorSeries].contains m
```

The downstream files below can be checked with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`.

<details>
<summary>Core downstream examples</summary>

```lean
import TDCSG

open Matrix TDCSG.Continuation.PeriodicSeries
open TDCSG.Physics.PhaseSector

noncomputable section

-- This test uses a nonzero column other than the identity column.
private def zeroResidue (n : ZMod 6) : ℂ := if n = 0 then 1 else 0

example : zeroResidue 1 = 0 ∧ (phase zeroResidue).rank = 1 := by
  refine ⟨by simp [zeroResidue, (by decide : (1 : ZMod 6) ≠ 0)], ?_⟩
  apply (phase_rank_one_iff_minors (r := 0) (by simp [zeroResidue])).mpr
  intro u n
  simp [zeroResidue, u.mul_right_eq_zero]

example : (phase (0 : ZMod 6 → ℂ)).rank = 0 := by
  rw [phase_rank]
  have h (ψ : DirichletCharacter ℂ 6) : project (0 : ZMod 6 → ℂ) ψ = 0 := by
    ext n
    simp [project]
  have : IsEmpty {ψ : DirichletCharacter ℂ 6 // project (0 : ZMod 6 → ℂ) ψ ≠ 0} :=
    ⟨fun ⟨ψ, hp⟩ ↦ hp (h ψ)⟩
  exact Fintype.card_eq_zero

example : (phase (fun n : ZMod 1 ↦ if n = 1 then 1 else 0)).rank = 1 := by
  simpa only [Nat.totient_one] using phase_rank_delta 1

example : (phase (fun n : ZMod 6 ↦ if n = 1 then 1 else 0)).rank = 2 := by
  rw [phase_rank_delta]
  decide

example : (phase signedThird).rank = 1 ∧ (table signedThird).rank ≠ 1 ∧
    1 / 2 < controlPoint ∧ controlPoint < 1 ∧
    extension 3 (fun n ↦ signedThird n) controlPoint = 0 :=
  signedThird_control

private def coeff (d : ℕ) : ℂ := if d = 1 then 1 else if d = 3 then -2 else 0

private theorem oneCharacter_value (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
  rw [Subsingleton.elim x (1 : ZMod 1), map_one]

private theorem coeff_support : ∀ d ∉ ({1, 3} : Finset ℕ), coeff d = 0 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  simp [coeff, hd.1, hd.2]

private theorem signed_rep :
    Represents signedThird (1 : DirichletCharacter ℂ 1) {1, 3} coeff := by
  refine ⟨coeff_support, fun n hn ↦ ?_⟩
  rw [convolution_eq_sum _ coeff_support hn, signedThird_natCast]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  by_cases h : 3 ∣ n <;>
    norm_num [TDCSG.Continuation.PeriodicSeries.control, coeff, dilate, h, oneCharacter_value]

example (s : ℂ) : cleared 3 (fun n ↦ signedThird n) s =
    (1 - 2 / (3 : ℂ) ^ s) *
      cleared 1 (fun n ↦ (1 : DirichletCharacter ℂ 1) n) s := by
  convert signed_rep.cleared_eq (by decide) s using 2
  norm_num [coeff, sub_eq_add_neg, neg_div]

example : mean 3 (fun n ↦ signedThird n) = 1 / 3 := by
  rw [signed_rep.mean_eq (by decide)]
  norm_num [coeff, mean, oneCharacter_value]

example : (reduced signedThird).trace = 1 :=
  trace_reduced (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by
    simpa [signedThird, Pi.zero_apply] using congrFun h (1 : ZMod 3)))

example (ψ : DirichletCharacter ℂ 3) :
    reduced signedThird *ᵥ wave ψ =
      ((mass (project signedThird ψ) : ℂ) / mass signedThird) • wave ψ :=
  reduced_wave signedThird ψ
```

</details>

<details>
<summary>Opt-in comparison examples</summary>

```lean
import TDCSG
import TDCSG.Continuation.PeriodicSeriesComparison

open TDCSG.Continuation.PeriodicSeries
open TDCSG.Physics.PhaseSector

example {s : ℂ} (hs : s ≠ 1) : extension 3 (fun n ↦ signedThird n) s =
    ZMod.LFunction signedThird s :=
  extension_eq_LFunction signedThird hs

example : ZMod.LFunction signedThird controlPoint = 0 := by
  rw [← extension_eq_LFunction signedThird (Complex.ofReal_ne_one.mpr controlPoint_mem.2.ne)]
  exact signedThird_control.2.2.2.2

#check extension_eq_LFunction
#print axioms extension_eq_LFunction
```

</details>
