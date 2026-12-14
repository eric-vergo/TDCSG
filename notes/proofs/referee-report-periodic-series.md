# Referee report on periodic Dirichlet series

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The scalar continuation, residue and exact path domain pass independent
review. They apply to every complex coefficient sequence with a positive
period. From a germ in the absolute half-plane, a path lifts if the
coefficient mean vanishes or the path avoids one at every time. The
terminal germ is the continued function at the endpoint. The public
entry point is `TDCSG.Continuation.PeriodicSeries` via `import TDCSG`.
[Construction](holonomy-periodic-series.md) ·
[Public theorem](../../TDCSG/Continuation/PeriodicSeries.lean)

The scalar argument starts from complex powers, mean value estimates
and ordinary series operations. The identity theorem is used after the
analytic functions have been constructed. The separate comparison module
identifies the result with Mathlib's `ZMod.LFunction` off one. The
signed primitive determinant identity and transfer operator analysis
remain written arguments with finite computational checks.
[Downstream comparison](../../TDCSG/Continuation/PeriodicSeriesComparison.lean) ·
[Orbit determinant scope](physics-orbit-determinants.md)

## Proof checks

1. The sum of a period starting at one equals the sum starting at zero
   because the coefficients at zero and at the period are equal.
   Subtracting the mean of partial sums preserves the first-difference
   identity and permits iteration inside the same centered periodic
   family. The first boundary term has the sign `-primitive q a 0`.
   The order-zero chart agrees with the ordinary series by `HasSum`.
   [Primitives](../../TDCSG/Continuation/PeriodicSeriesBasic.lean) ·
   [Chart agreement](../../TDCSG/Continuation/PeriodicSeriesCharts.lean)
2. Each chart controls its terms on the intersection of the open set
   where `p < s.re + k` and the open set where the modulus of the rising
   factorial is bounded. Here `p > 1` is fixed around the specified
   point. The chart depth can be held fixed on a neighborhood even
   though its global definition varies with the real part. For the
   truncation theorem the shifted tail starts at index `N + 1`,
   the telescoping majorant starts at `N`, and the denominator is
   `s.re + k - 1`. All three matter for the finite bound.
   [Analytic charts](../../TDCSG/Continuation/PeriodicSeriesCharts.lean) ·
   [Truncation](../../TDCSG/Continuation/PeriodicSeriesTail.lean)
3. The sieve sum uses a finite bijection on multiples for centering
   and an injection on positive multiples to prove the exact
   ordinary-series identity. Cross multiplication is entire, including
   at zeros of either denominator. Two and three have no equal positive
   powers, so at each point other than one a nonzero denominator
   supplies an analytic quotient on an open neighborhood.
   [Two bases](../../TDCSG/Continuation/PeriodicSeriesBases.lean)
4. The pole argument uses ordered partial sums at one. Boundedness of
   the centered primitive makes the endpoint term tend to zero. The
   harmonic difference on the last window gives `mean q a * Real.log b`
   for the numerator. The analytic divided difference of the
   denominator then gives the entire cleared function and the
   punctured limit. At mean zero, `extension` uses the entire chart
   and supplies its value at one. The alternating control explicitly
   distinguishes this value from totalized division.
   [Pole and residue](../../TDCSG/Continuation/PeriodicSeriesPole.lean) ·
   [Choice at one](../../TDCSG/Continuation/PeriodicSeriesPath.lean)
5. For an alleged lift through one, restriction to the portion ending
   at that visit retains a continuous lift of the original germ.
   Multiplication by the lift of `s - 1` produces a terminal germ
   with value zero. Uniqueness identifies it with the cleared germ,
   whose value is exactly the coefficient mean. The converse is an
   analytic section on the image of the path. The word-transport
   statement quantifies over arbitrary proposed endpoint germs, so it
   gives the graph as well as the domain.
   [Path and transport](../../TDCSG/Continuation/PeriodicSeriesPath.lean)

The continuation is a usable input to comparisons of finite Taylor
observations in the spectral and detector tracks. The next numerical
test is to compute the same scalar value with the two quotients near
a zero of one denominator, choosing truncation depth and base from
the certified error and the observed conditioning.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,954 jobs with 20 existing unused-tactic warnings in the
eightfold and twelvefold critical-radius files. The separate build of
`TDCSG.Continuation.PeriodicSeriesComparison` passed 8,131 jobs with
the same warnings. All nine assigned source files passed
`lake env lean` individually. `lake test` passed 4,654 engine checks.
PILean checked all 16 animations with zero errors and no labels closer
than three pixels.

The fresh downstream examples below exercise the public path API on
both sides of the obstruction, including a loop with endpoints at
two and midpoint at one. They also test the initial sum, exact
truncation, the removable case at one, a Dirichlet character and the
value of Mathlib's Riemann zeta function at minus one.

All 109 public declarations in the eight core modules, including
generated declarations, passed `#check` and `#print axioms` after
`import TDCSG`. The two generated match helpers raised the usual
warning about unstable names. The separate comparison theorem also
passed both commands with its own import. Across both batches the
axioms were `propext`, `Classical.choice` and `Quot.sound`. The source
scan found zero proof placeholders, uses of `native_decide` or new
axiom declarations.

The default Lean 4.36.0 kernel accepted each export from an empty
environment. The 309,084,901-byte core export contains 36,584 theorems,
9,654 definitions, 949 inductive types, 1,040 constructors and 951
recursors. The separate 383,261,542-byte export starts from the
comparison theorem. The exports contain all the assigned roots with
their expected declaration kinds. The replay uses Lean's own kernel.

| Defining module under `TDCSG.Continuation` | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `PeriodicSeries` | 4 | 0 | 0 | 0 | 0 |
| `PeriodicSeriesBases` | 13 | 4 | 0 | 0 | 0 |
| `PeriodicSeriesBasic` | 18 | 12 | 1 | 1 | 1 |
| `PeriodicSeriesCharts` | 11 | 0 | 0 | 0 | 0 |
| `PeriodicSeriesExamples` | 15 | 3 | 0 | 0 | 0 |
| `PeriodicSeriesPath` | 6 | 1 | 0 | 0 | 0 |
| `PeriodicSeriesPole` | 11 | 3 | 0 | 0 | 0 |
| `PeriodicSeriesTail` | 4 | 1 | 0 | 0 | 0 |
| `PeriodicSeriesComparison` | 1 | 0 | 0 | 0 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the following selector. Run both `#check` and `#print axioms` on
each public declaration, counting wrapped output as part of the same
axiom list.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.PeriodicSeries, `TDCSG.Continuation.PeriodicSeriesBases,
    `TDCSG.Continuation.PeriodicSeriesBasic, `TDCSG.Continuation.PeriodicSeriesCharts,
    `TDCSG.Continuation.PeriodicSeriesExamples, `TDCSG.Continuation.PeriodicSeriesPath,
    `TDCSG.Continuation.PeriodicSeriesPole, `TDCSG.Continuation.PeriodicSeriesTail].contains m
```

For the comparison export, use `TDCSG.Continuation.PeriodicSeriesComparison`
as the module argument to `lake env leanexport` and
`TDCSG.Continuation.PeriodicSeries.extension_eq_LFunction` as the single
root. Replay the resulting export with `lake env leanchecker --from-export`.
Use the same environment as for the build. Save each example block
below in a fresh file and pass it to
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`.

<details>
<summary>Core downstream examples</summary>

```lean
import TDCSG

open Filter Finset Topology
open TDCSG.Continuation
open TDCSG.Continuation.PeriodicSeries

noncomputable section

private def fromTwoToOne : Path (2 : ℂ) 1 :=
  Path.ofLine (f := fun t : ℝ ↦ 2 - (t : ℂ)) (by fun_prop) (by norm_num) (by norm_num)

private def viaOne : Path (2 : ℂ) 2 := fromTwoToOne.trans fromTwoToOne.symm

private theorem viaOne_midpoint :
    viaOne ⟨1 / 2, by norm_num⟩ = 1 := by
  rw [viaOne, Path.trans_apply]
  have h : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  rw [dite_eq_left h]
  have harg : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : unitInterval) = 1 := by
    apply Subtype.ext
    norm_num
  rw [harg]
  exact fromTwoToOne.target

private def oneSequence : ℕ → ℂ := fun _ ↦ 1

private theorem oneSequence_periodic : Function.Periodic oneSequence 1 := fun _ ↦ rfl

private theorem oneSequence_mean : mean 1 oneSequence = 1 := by simp [mean, oneSequence]

example : extension 1 oneSequence (-1) = -1 / 12 := by
  rw [extension, oneSequence_mean, ite_eq_right one_ne_zero]
  exact constant_neg_one

example (s : ℂ) (hs : 1 < s.re) :
    extension 1 oneSequence s = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  rw [extension_eq_series (by decide) oneSequence_periodic hs]
  simp only [series, oneSequence, one_mul, delta_zero_nat]

example :
    Tendsto (fun s ↦ (s - 1) * quotient 1 oneSequence s)
      (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
  simpa only [oneSequence_mean] using tendsto_residue (by decide) oneSequence_periodic

example : (series 0 oneSequence : Germ (𝓝 (2 : ℂ)) ℂ) ∉
    AnalyticPath.domain viaOne := by
  intro h
  have hd := (PeriodicSeries.mem_domain_iff (γ := viaOne)
    (by decide) oneSequence_periodic (by norm_num)).mp h
  rcases hd with hd | hd
  · rw [oneSequence_mean] at hd
    exact one_ne_zero hd
  · exact hd ⟨1 / 2, by norm_num⟩ viaOne_midpoint

example : AnalyticPath.Lift viaOne (series 0 chiThree) (extension 3 chiThree) := by
  apply lift_series chiThree_centered.pos chiThree_centered.periodic (by norm_num)
  exact Or.inl (by simp [mean, chiThree_centered.total])

example : extension 3 chiThree 0 = 1 / 3 := by
  rw [extension, ite_eq_left (by simp [mean, chiThree_centered.total])]
  exact chiThree_zero

private def aboveOne : Path (2 : ℂ) (2 + Complex.I) :=
  Path.ofLine (f := fun t : ℝ ↦ 2 + (t : ℂ) * Complex.I)
    (by fun_prop) (by norm_num) (by norm_num)

private theorem aboveOne_avoids (t : unitInterval) : aboveOne t ≠ 1 := by
  intro h
  have he := congrArg Complex.re h
  change (2 + ((t : ℝ) : ℂ) * Complex.I).re = _ at he
  norm_num [Complex.add_re, Complex.mul_re] at he

example {D : AnalyticPath.ResidueChart} (hD : AnalyticPath.UniversalWordChart D)
    (u : Germ (𝓝 (2 + Complex.I)) ℂ) :
    AnalyticPath.WordTransport D aboveOne (series 0 oneSequence) u ↔
      u = (extension 1 oneSequence : Germ (𝓝 (2 + Complex.I)) ℂ) := by
  rw [wordTransport_iff hD (by decide) oneSequence_periodic (by norm_num)]
  simp [aboveOne_avoids]

example (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) (extension 1 oneSequence s) := by
  simpa only [oneSequence] using hasSum_extension (by decide) oneSequence_periodic hs

example :
    quotient 2 (sieve 2 oneSequence) 1 = 0 ∧
      extension 2 (sieve 2 oneSequence) 1 = (Real.log 2 : ℂ) := by
  constructor
  · simp [quotient, factor]
  · have hc := centered_sieve (by decide : 0 < 2) (by decide) oneSequence_periodic
    rw [extension, ite_eq_left (by simp [mean, hc.total])]
    have h := numerator_one (by decide : 0 < 2) (by decide) oneSequence_periodic
    simpa [numerator, oneSequence_mean] using h

example : entire 3 chiThree (-1) = truncate 3 chiThree 3 5 (-1) := by
  have hc (n : ℕ) : ‖chiThree n‖ ≤ 1 := by
    unfold chiThree
    split_ifs <;> norm_num
  have h := norm_entire_sub_truncate_le chiThree_centered hc
    (N := 5) (k := 3) (s := -1) (by decide) (by norm_num)
  have hr : rising 3 (-1) = 0 := by norm_num [rising]
  rw [hr, mul_zero, zero_mul, zero_div] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
```

</details>

<details>
<summary>Comparison and character examples</summary>

```lean
import TDCSG
import TDCSG.Continuation.PeriodicSeriesComparison
import Mathlib.NumberTheory.DirichletCharacter.Basic

open Finset
open TDCSG.Continuation.PeriodicSeries

private theorem centeredCharacter {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : Centered q (fun n ↦ χ (n : ZMod q)) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  refine ⟨hq, fun n ↦ by simp [Nat.cast_add], ?_⟩
  trans ∑ z : ZMod q, χ z
  · refine sum_bij (fun n _ ↦ (n : ZMod q)) (by simp) ?_ ?_ (by simp)
    · intro n hn m hm h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),
        ZMod.val_natCast_of_lt (mem_range.mp hm)] using congrArg ZMod.val h
    · intro z _
      exact ⟨z.val, mem_range.mpr z.val_lt, z.natCast_zmod_val⟩
  · exact MulChar.sum_eq_zero_of_ne_one hχ

example {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    AnalyticAt ℂ (entire q (fun n ↦ χ (n : ZMod q))) s :=
  analyticAt_entire (centeredCharacter hq χ hχ) s

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    extension q (fun n ↦ χ (n : ZMod q)) (-1) = ZMod.LFunction χ (-1) :=
  extension_eq_LFunction (fun z ↦ χ z) (by norm_num)

example : riemannZeta (-1) = -1 / 12 := by
  have h := extension_eq_LFunction (fun _ : ZMod 1 ↦ (1 : ℂ))
    (s := -1) (by norm_num)
  rw [ZMod.LFunction_modOne_eq, one_mul, extension, ite_eq_right (by simp [mean])] at h
  exact h.symm.trans constant_neg_one

#check extension_eq_LFunction
#print axioms extension_eq_LFunction
```

</details>
