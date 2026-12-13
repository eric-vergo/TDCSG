/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.IntervalExamples
public import TDCSG.Continuation.Cost
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements

/-!
# Actual return words on the critical chords

For each branch we check the two endpoint trajectories in the cyclotomic model.
The corresponding global word translates the whole plane, and every disk test is
strict on the open branch. The half-open convention chooses the second word at
the shared switch and the third at the wrap.
-/

@[expose] public section

open Set
open scoped goldenRatio Real

namespace TDCSG.Suspension

open Continuation Five.Cyc CriticalRadius

noncomputable section

/-- Endpoint disk tests and the global displacement of one branch. -/
structure Branch (n : ℕ) (v : ℂ) (w : List Letter) (a b d : ℝ) : Prop where
  valid : WordValid n (criticalRadius n) w (a • v) (b • v)
  translate : ∀ z, globalWord n w z = z + d • v

/-- Return data with a common switch at `1 - φ` and a wrap at `cut`. -/
structure Chord (n : ℕ) where
  dir : ℂ
  half : ℝ
  cut : ℝ
  step : ℝ
  first : List Letter
  second : List Letter
  third : List Letter
  order_ne : n ≠ 0
  radius_pos : 0 < criticalRadius n
  dir_ne : dir ≠ 0
  left_lt : -half < 1 - φ
  switch_lt : 1 - φ < cut
  cut_lt : cut < half
  cut_eq : cut = half - step
  distinct : first ≠ second
  left : Branch n dir first (-half) (1 - φ) step
  middle : Branch n dir second (1 - φ) cut step
  right : Branch n dir third cut half (step - 2 * half)

namespace Chord

variable {n : ℕ} (C : Chord n)

/-- The planar seed at chord coordinate `t`. -/
def point (t : ℝ) : ℂ := t • C.dir

/-- The return word at a phase, with both ties assigned to the right branch. -/
def word (t : ℝ) : List Letter :=
  if t < 1 - φ then C.first else if t < C.cut then C.second else C.third

/-- Addition modulo the length of the chord, on the half-open chart. -/
def next (t : ℝ) : ℝ :=
  if t < C.cut then t + C.step else t + C.step - 2 * C.half

/-- Convert a normalized phase to a chord coordinate. -/
def phase (x : ℝ) : ℝ := (2 * x - 1) * C.half

/-- Normalized return increment. -/
def tau : ℝ := C.step / (2 * C.half)

theorem half_pos : 0 < C.half := by linarith [C.left_lt, C.switch_lt, C.cut_lt]

theorem tau_mem : C.tau ∈ Ioo 0 1 := by
  have h := C.half_pos
  exact ⟨div_pos (by linarith [C.cut_lt, C.cut_eq]) (by positivity),
    (div_lt_one (by positivity : 0 < 2 * C.half)).mpr
      (by linarith [C.left_lt, C.switch_lt, C.cut_eq])⟩

theorem phase_mem {x : ℝ} (hx : x ∈ Ico 0 1) : C.phase x ∈ Ico (-C.half) C.half := by
  unfold phase
  constructor
  · nlinarith [mul_nonneg hx.1 C.half_pos.le]
  · nlinarith [mul_lt_mul_of_pos_right hx.2 C.half_pos]

theorem phase_lt_cut_iff (x : ℝ) : C.phase x < C.cut ↔ x + C.tau < 1 := by
  rw [phase, C.cut_eq, add_comm x, ← lt_sub_iff_add_lt, tau,
    div_lt_iff₀ (by linarith [C.half_pos] : 0 < 2 * C.half)]
  constructor <;> intro h <;> linarith

theorem next_phase {x : ℝ} (hx : x ∈ Ico 0 1) :
    C.next (C.phase x) = C.phase (Int.fract (x + C.tau)) := by
  have h : C.tau * (2 * C.half) = C.step :=
    div_mul_cancel₀ _ (by linarith [C.half_pos] : 2 * C.half ≠ 0)
  simp only [next, C.phase_lt_cut_iff, Int.fract]
  split
  next hlt =>
    rw [Int.floor_eq_zero_iff.mpr ⟨add_nonneg hx.1 C.tau_mem.1.le, hlt⟩]
    unfold phase
    push_cast
    linear_combination -h
  next hle =>
    have hf : ⌊x + C.tau⌋ = 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨not_lt.mp hle, add_lt_add hx.2 C.tau_mem.2⟩
    rw [hf]
    unfold phase
    push_cast
    linear_combination -h

end Chord

open IntervalWalk

private theorem checked {M : Model} {n : ℕ} (hM : M.IsSound n) (hn : n ≠ 0)
    (hr : √(M.α + M.β * φ) ≤ criticalRadius n) {w : List Letter} {V : Five.Cyc}
    (hV : embed V ≠ 0) {p q s t i j : ℤ}
    (hlt : (p + q * φ : ℝ) < s + t * φ)
    (hcheck : M.wordCheck w (linePt V p q) (linePt V s t)
      (linePt V (p + i) (q + j)) (linePt V (s + i) (t + j)) = true) :
    Branch n (embed V) w (p + q * φ) (s + t * φ) (i + j * φ) := by
  obtain ⟨hw, hp, hs⟩ := valid_and_run_of_wordCheck hM hr hcheck
  refine ⟨by simpa only [embed_linePt, Complex.real_smul] using hw, ?_⟩
  have he (a b : ℤ) : embed (linePt V a b) = embed V * linePoint (a + b * φ) 0 := by
    simp [embed_linePt, linePoint, mul_comm]
  have ha (a b : ℤ) : ((a + i : ℤ) : ℝ) + (b + j : ℤ) * φ =
      (a + b * φ) + (i + j * φ) := by push_cast; ring
  simp only [he, ha] at hp hs
  have h := globalWord_translation_of_endpoints (a := 0) (b := i + j * φ) hn hV hlt.ne
    (by simpa only [add_zero] using hp) (by simpa only [add_zero] using hs)
  simpa only [sub_zero, Complex.real_smul, mul_comm (embed V)] using h.2

private theorem five_le : √(pentagon.α + pentagon.β * φ) ≤ criticalRadius 5 := by
  rw [criticalRadius_five]
  simp [pentagon]

/-- The fivefold chord, in units of `ζ - ζ²`. -/
def fiveChord : Chord 5 where
  dir := embed Five.pointE
  half := 1
  cut := 3 - 2 * φ
  step := 2 * φ - 2
  first := Five.word₁
  second := Five.word₂
  third := Five.word₃
  order_ne := by decide
  radius_pos := by rw [criticalRadius_five]; positivity
  dir_ne := Five.embed_pointE_ne_zero
  left_lt := by linarith [Real.goldenRatio_lt_two]
  switch_lt := by linarith [Real.goldenRatio_lt_two]
  cut_lt := by linarith [Real.one_lt_goldenRatio]
  cut_eq := by ring
  distinct := by decide
  left := by
    convert checked pentagon_isSound (by decide) five_le Five.embed_pointE_ne_zero
      (w := Five.word₁) (p := -1) (q := 0) (s := 1) (t := -1) (i := -2) (j := 2)
      (by push_cast; linarith only [Real.goldenRatio_lt_two]) (by decide) using 1 <;>
      push_cast <;> ring
  middle := by
    convert checked pentagon_isSound (by decide) five_le Five.embed_pointE_ne_zero
      (w := Five.word₂) (p := 1) (q := -1) (s := 3) (t := -2) (i := -2) (j := 2)
      (by push_cast; linarith only [Real.goldenRatio_lt_two]) (by decide) using 1 <;>
      push_cast <;> ring
  right := by
    convert checked pentagon_isSound (by decide) five_le Five.embed_pointE_ne_zero
      (w := Five.word₃) (p := 3) (q := -2) (s := 1) (t := 0) (i := -4) (j := 2)
      (by push_cast; linarith only [Real.one_lt_goldenRatio]) (by decide) using 1 <;>
      push_cast <;> ring

private theorem ten_le : √(Ten.model.α + Ten.model.β * φ) ≤ criticalRadius 10 :=
  Ten.sqrt_model_le criticalRadius_ten.ge

/-- The tenfold chord in units of `ζ²`, with half-length `2φ - 1 = √5`. -/
def tenChord : Chord 10 where
  dir := embed Ten.dirU
  half := 2 * φ - 1
  cut := 1
  step := 2 * φ - 2
  first := Ten.word₁
  second := Ten.word₂
  third := Ten.word₃
  order_ne := by decide
  radius_pos := by rw [criticalRadius_ten]; exact Real.sqrt_pos.mpr (by
    linarith [Real.goldenRatio_lt_two])
  dir_ne := Ten.embed_dirU_ne_zero
  left_lt := by linarith [Real.one_lt_goldenRatio]
  switch_lt := by linarith [Real.one_lt_goldenRatio]
  cut_lt := by linarith [Real.one_lt_goldenRatio]
  cut_eq := by ring
  distinct := by decide
  left := by
    convert checked Ten.model_isSound (by decide) ten_le Ten.embed_dirU_ne_zero
      (w := Ten.word₁) (p := 1) (q := -2) (s := 1) (t := -1) (i := -2) (j := 2)
      (by push_cast; linarith only [Real.one_lt_goldenRatio]) (by decide) using 1 <;>
      push_cast <;> ring
  middle := by
    convert checked Ten.model_isSound (by decide) ten_le Ten.embed_dirU_ne_zero
      (w := Ten.word₂) (p := 1) (q := -1) (s := 1) (t := 0) (i := -2) (j := 2)
      (by push_cast; linarith only [Real.one_lt_goldenRatio]) (by decide) using 1 <;>
      push_cast <;> ring
  right := by
    convert checked Ten.model_isSound (by decide) ten_le Ten.embed_dirU_ne_zero
      (w := Ten.word₃) (p := 1) (q := 0) (s := -1) (t := 2) (i := 0) (j := -2)
      (by push_cast; linarith only [Real.one_lt_goldenRatio]) (by decide) using 1 <;>
      push_cast <;> ring
end
end TDCSG.Suspension
end
