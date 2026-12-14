/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripRecoveryBasic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Recovering planar positions using calibrated projections

A known countable universe admits a single separating projection. For unrestricted finite
samples a first separating scan supplies the gap needed to choose one transverse tilt.
-/

@[expose] public section

open TDCSG.Continuation TDCSG.Supercritical.GoldenIsotropy TDCSG.CriticalRadius

namespace TDCSG.Tensor.StripRecovery

noncomputable section

open Taylor Set

/-- Projection along a calibrated normal `(1,t)`, without unit normalization. -/
def coord (t : ℝ) (p : ℂ) := p.re + t * p.im

/-- All unrestricted affine words, including the empty word. -/
def affineSites (n : ℕ) (p : ℂ) := range fun w : List Letter ↦ globalWord n w p

/-- Decode by intersecting the known universe with the detected fibres. -/
def locate (U : Set ℂ) (t : ℝ) (S : Scan) := U ∩ coord t ⁻¹' sites S

/-- Decode by intersecting two detected families of lines in a bounded window. -/
def locateTwo (t ε B : ℝ) (S T : Scan) :=
  {p : ℂ | |p.im| ≤ B ∧ coord t p ∈ sites S ∧ coord (t + ε) p ∈ sites T}

/-- A certified lower bound for the spacing of the first detected coordinates. -/
def Gap (S : Scan) (δ : ℝ) : Prop := ∀ a ∈ sites S, ∀ b ∈ sites S, a < b → δ ≤ b - a

variable {F : Type*} [Fintype F] {z : F → ℂ} {r t ε δ B : ℝ} {U : Set ℂ}

/-- Every physical orbit, at every radius, is included in the fixed word universe. -/
theorem orbit_subset_affineSites {n : ℕ} (hn : n ≠ 0) (p : ℂ) :
    orbit n n r r p ⊆ affineSites n p := by
  rw [← image_reachableFrames_eq_orbit hn]
  rintro _ ⟨f, hf, rfl⟩
  change ReachableFrame n r p f at hf
  induction hf with
  | one => exact ⟨[], by simp [globalWord]⟩
  | @step u b c _ hc _ ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨l, h₁, h₂⟩ : ∃ l : Letter, l.center = c ∧ l.factor n = Letter.factor n .a := by
      rcases hc with h | h
      · exact ⟨.a, Eq.symm h, rfl⟩
      · exact ⟨.b, Eq.symm h, rfl⟩
    refine ⟨w ++ [l], ?_⟩
    dsimp only at hw ⊢
    rw [Family.globalWord_append, hw]
    simp only [globalWord, Letter.glob, h₁, h₂]
    ring

theorem affineSites_countable (n : ℕ) (p : ℂ) : (affineSites n p).Countable := by
  have h : (univ : Set Letter) = {.a, .aInv, .b, .bInv} := by
    ext l
    cases l <;> simp
  have : Countable Letter := countable_univ_iff.mp (by rw [h]; simp)
  exact countable_range _

/-- Outside a countable exceptional set the detector separates all possible sites at once. -/
theorem generic (hU : U.Countable) : {s | ¬ InjOn (coord s) U}.Countable := by
  let bad := fun p : ℂ × ℂ ↦ (p.2.re - p.1.re) / (p.1.im - p.2.im)
  refine ((hU.prod hU).image bad).mono ?_
  intro s hs
  by_contra h
  apply hs
  intro p hp q hq he
  dsimp [coord] at he
  by_cases hi : p.im = q.im
  · rw [hi] at he
    exact Complex.ext (by linarith) hi
  exact (h ⟨(p, q), ⟨hp, hq⟩, (div_eq_iff (sub_ne_zero.mpr hi)).mpr (by linarith)⟩).elim

/-- Choose the direction before the radius, path lengths or finite sample. -/
theorem affine_direction (n : ℕ) (p : ℂ) :
    ∃ t, InjOn (coord t) (affineSites n p) := by
  obtain ⟨s, hs⟩ := (Set.Countable.dense_compl ℝ (generic (affineSites_countable n p))).nonempty
  exact ⟨s, not_not.mp hs⟩

variable (hz : ∀ i, z i ∈ earlierCore r)

include hz in
/-- One calibrated direction recovers the actual planar support inside a known universe. -/
theorem locate_eq (ht : InjOn (coord t) U) (hu : range z ⊆ U) (hi : Function.Injective z) :
    locate U t (scan r z 10 (coord t ∘ z)) = z '' {i | Visible r z i} := by
  have hx : Function.Injective (coord t ∘ z) :=
    fun i j he ↦ hi (ht (hu ⟨i, rfl⟩) (hu ⟨j, rfl⟩) he)
  ext p
  rw [locate, mem_inter_iff, mem_preimage, mem_sites hz hx]
  constructor
  · rintro ⟨hp, i, he, hv⟩
    exact ⟨i, hv, ht (hu ⟨i, rfl⟩) hp he⟩
  · rintro ⟨i, hv, rfl⟩
    exact ⟨hu ⟨i, rfl⟩, i, rfl, hv⟩

/-- The first scan determines some positive gap, even with fewer than two detections. -/
theorem exists_gap {S : Scan} (hs : (sites S).Finite) : ∃ δ, 0 < δ ∧ Gap S δ := by
  let A := {p ∈ sites S ×ˢ sites S | p.1 < p.2}
  have ha : A.Finite := (hs.prod hs).sep _
  by_cases ne : A.Nonempty
  · obtain ⟨⟨a, b⟩, h, hmin⟩ := ha.toFinset.exists_min_image
      (fun p ↦ p.2 - p.1) (ha.toFinset_nonempty.mpr ne)
    exact ⟨b - a, sub_pos.mpr (ha.mem_toFinset.mp h).2,
      fun u hu v hv huv ↦ hmin (u, v) (ha.mem_toFinset.mpr ⟨⟨hu, hv⟩, huv⟩)⟩
  · exact ⟨1, one_pos, fun u hu v hv huv ↦ (ne ⟨(u, v), ⟨hu, hv⟩, huv⟩).elim⟩

/-- Tilted spacing after independent errors bounded by `η` on the projected coordinates. -/
theorem tilted_gap {p q : ℂ} {a b η : ℝ} (he : 0 ≤ ε)
    (hp : |p.im| ≤ B) (hq : |q.im| ≤ B) (hg : δ ≤ coord t q - coord t p)
    (ha : |a - coord (t + ε) p| ≤ η) (hb : |b - coord (t + ε) q| ≤ η) :
    δ - 2 * B * ε - 2 * η ≤ b - a := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 he
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hq).1 he
  rw [abs_le] at ha hb
  unfold coord at hg ha hb
  linarith

/-- Error on the transverse coordinate after matching. -/
theorem transverse_error {p : ℂ} {a b η : ℝ} (he : 0 < ε)
    (ha : |a - coord t p| ≤ η) (hb : |b - coord (t + ε) p| ≤ η) :
    |(b - a) / ε - p.im| ≤ 2 * η / ε := by
  rw [abs_le, ← neg_div, le_sub_iff_add_le, div_add' _ _ _ he.ne']
  rw [abs_le] at ha hb
  unfold coord at ha hb
  constructor
  · rw [div_le_div_iff_of_pos_right he]
    linarith
  · rw [sub_le_iff_le_add, div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
    linarith

/-- Within the union of candidate vertical windows over the first support,
the second projection is injective. -/
theorem tilt_injOn {S : Scan} (hg : Gap S δ) (he : 0 < ε) (hm : 2 * B * ε < δ) :
    InjOn (coord (t + ε)) {p | |p.im| ≤ B ∧ coord t p ∈ sites S} := by
  have strict (p q : ℂ) (hp : |p.im| ≤ B ∧ coord t p ∈ sites S)
      (hq : |q.im| ≤ B ∧ coord t q ∈ sites S) (hl : coord t p < coord t q) :
      coord (t + ε) p < coord (t + ε) q := by
    have h := tilted_gap he.le hp.1 hq.1 (hg _ hp.2 _ hq.2 hl)
      (a := coord (t + ε) p) (b := coord (t + ε) q) (η := 0) (by simp) (by simp)
    linarith
  intro p hp q hq ha
  rcases lt_trichotomy (coord t p) (coord t q) with hl | hl | hl
  · exact ((strict p q hp hq hl).ne ha).elim
  · dsimp [coord] at hl ha
    have hi : p.im = q.im := mul_left_cancel₀ he.ne' (by linarith : ε * p.im = ε * q.im)
    rw [hi] at hl
    exact Complex.ext (by linarith) hi
  · exact ((strict q p hq hp hl).ne ha.symm).elim

include hz in
theorem finite_sites (hx : Function.Injective (coord t ∘ z)) :
    (sites (scan r z 10 (coord t ∘ z))).Finite := by
  apply (finite_range (coord t ∘ z)).subset
  intro a ha
  obtain ⟨i, hi, -⟩ := (mem_sites hz hx a).mp ha
  exact ⟨i, hi⟩

include hz in
/-- Two scans recover any fully visible finite sample with a separating first projection.
The second direction can be chosen using only the first scan and a height bound. -/
theorem locateTwo_eq (hx : Function.Injective (coord t ∘ z))
    (hv : ∀ i, Visible r z i) (hb : ∀ i, |(z i).im| ≤ B) (he : 0 < ε)
    (hm : 2 * B * ε < δ) (hg : Gap (scan r z 10 (coord t ∘ z)) δ) :
    locateTwo t ε B (scan r z 10 (coord t ∘ z)) (scan r z 10 (coord (t + ε) ∘ z)) =
      range z := by
  let U := {p : ℂ | |p.im| ≤ B ∧ coord t p ∈ sites (scan r z 10 (coord t ∘ z))}
  have hu : range z ⊆ U := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hb i, (mem_sites hz hx _).mpr ⟨i, rfl, hv i⟩⟩
  have ht : InjOn (coord (t + ε)) U := tilt_injOn hg he hm
  have hl := locate_eq hz ht hu (fun i j he ↦ hx (congrArg (coord t) he))
  have hS : {i | Visible r z i} = univ := eq_univ_of_forall hv
  rw [hS, image_univ] at hl
  exact Eq.trans (by ext; exact and_assoc.symm) hl

end

end TDCSG.Tensor.StripRecovery
