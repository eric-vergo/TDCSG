/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.QuarticTracksRank
public import TDCSG.CriticalRadius.QuarticTracksRound
public import TDCSG.Walls.MixedSpellingWord
import TDCSG.CriticalRadius.FrameRatePacking

/-!
# Mixed returns from pairs of frames

Paths with the same linear part give translations in the coordinates
of the original seed. The two constituent paths can be replayed from
different nearby seeds and joined at their common endpoint.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.QuarticTracks

open Complex Set Metric Submodule Physics.SpinMask Walls.MixedSpelling ProjectionHeight
open FrameRate (offset)

variable {m n : ℕ} {p d : ℂ} {r s δ : ℝ}

/-- Short shifts of the seed between equal linear parts. Each of the
two frames is reached from the same seed at the lower radius. -/
def shifts (m n : ℕ) (r : ℝ) (p : ℂ) (δ : ℝ) : Set ℂ :=
  {d | ‖d‖ ≤ δ ∧ ∃ f ∈ frames m n (closedBall p r), ∃ g ∈ frames m n (closedBall p r),
    f.1 = g.1 ∧ d = offset f - offset g}

/-- Integrality with a conjugate bound depending on the chosen paths. -/
theorem shifts_size (hN : m.lcm n ≠ 0) (hd : d ∈ shifts m n r p δ) :
    ∃ H, CyclotomicSize (m.lcm n) H d := by
  have size {f} (hf : f ∈ frames m n (closedBall p r)) :
      ∃ H, CyclotomicSize (m.lcm n) H (offset f) := by
    obtain ⟨i, hi⟩ := hf
    obtain ⟨hu, hb⟩ := hi.bounds hN
    have he : f.1⁻¹ ^ m.lcm n = 1 := by rw [inv_pow, hu, inv_one]
    rw [offset, div_eq_mul_inv]
    exact ⟨_, hb.mul (.of_pow_eq_one hN he)⟩
  obtain ⟨_, _, hf, _, hg, _, rfl⟩ := hd
  obtain ⟨_, hf⟩ := size hf
  obtain ⟨_, hg⟩ := size hg
  exact ⟨_, hf.sub hg⟩

theorem shifts_le (hN : m.lcm n ≠ 0) :
    span ℚ (shifts m n r p δ) ≤ (cyclotomicField (m.lcm n)).toSubmodule := by
  apply span_le.mpr
  intro x hx
  obtain ⟨_, z, rfl, _⟩ := shifts_size hN hx
  exact z.2

/-- Infinite physical range forces arbitrarily short nonzero shifts. -/
theorem exists_shift (hN : m.lcm n ≠ 0) (hp : (orbit m n r r p).Infinite)
    (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ shifts m n r p δ, z ≠ 0 ∧ ‖z‖ < ε := by
  let L := max 1 (1 / min δ ε)
  have hL : 1 ≤ L := le_max_left _ _
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hmin : 1 / L ≤ min δ ε := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ (lt_min hδ hε)).mp (le_max_right _ _)
  obtain ⟨T, color, _, hm, hc⟩ := FrameRate.grid hN (le_max_left r 2)
    (le_max_right _ _) hL p
  have hi : (frames m n (closedBall p r)).Infinite := by
    intro hf
    apply hp
    rw [← image_frames_eq_orbit hN]
    exact hf.image _
  obtain ⟨f, hf, g, hg, hne, he⟩ :=
    hi.exists_ne_map_eq_of_mapsTo (show MapsTo color _ (T : Set _) from hm) T.finite_toSet
  obtain ⟨hu, hd⟩ := hc f hf g hg he
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp (hd.trans_le hmin)
  refine ⟨_, ⟨hd₁.le, f, hf, g, hg, hu, rfl⟩, ?_, hd₂⟩
  have h : g.1 ≠ 0 := norm_ne_zero_iff.mp
    ((norm_eq_one_of_pow_eq_one (hg.choose_spec.bounds hN).1 hN).trans_ne one_ne_zero)
  intro e
  apply hne
  rw [sub_eq_zero, offset, offset, hu] at e
  exact Prod.ext hu (div_left_inj₀ h |>.mp e)

private theorem path_word (hN : m.lcm n ≠ 0) {f : ℂ × ℂ} {i : ℕ}
    (hf : ProjectionHeight.Path m n (closedBall p r) i f) :
    ∃ w : Word, Active m n r w p ∧ ∀ y, point m n w y = f.1 * y + f.2 := by
  induction hf with
  | one => exact ⟨[], trivial, by simp [point]⟩
  | @step i j u b c h ht ha ih =>
    obtain ⟨w, hw, he⟩ := ih
    have hmem : dist (point m n w p) c ≤ r := by
      rw [he, dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (h.bounds hN).1 hN),
        dist_comm]
      exact mem_closedBall.mp ha
    obtain ⟨t, rfl, rfl⟩ : ∃ t : Bool, j = order m n t ∧ c = Physics.SpinMask.center t := by
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨false, rfl, rfl⟩
      · exact ⟨true, rfl, rfl⟩
    refine ⟨(t, 1) :: w, ⟨hw, hmem⟩, fun y ↦ ?_⟩
    simp only [point, he, rot, zpow_one, root, Letter.factor]
    ring

/-- A translation as a global map, with every signed block active
at the specified initial point. -/
def Translates (m n : ℕ) (s : ℝ) (p d : ℂ) : Prop :=
  ∃ w : Word, Active m n s w p ∧ ∀ y, point m n w y = y + d

private theorem translate_iff {u : ℂ} {w : Word}
    (hw : Active m n s w (p + d)) (he : ∀ y, point m n w y = y + u) :
    Translates m n s p d ↔ Translates m n s p (d + u) := by
  constructor
  · rintro ⟨v, hv, hf⟩
    rw [← hf] at hw
    exact ⟨w ++ v, hw.append hv, fun y ↦ by rw [point_append, he, hf, add_assoc]⟩
  · rintro ⟨v, hv, hf⟩
    have hw' := hw.reverse
    rw [he, add_assoc, ← hf] at hw'
    refine ⟨undo w ++ v, hw'.append hv, fun y ↦ ?_⟩
    rw [point_append, hf, ← add_assoc, ← he, point_undo]

private theorem step (hN : m.lcm n ≠ 0) {u : ℂ} (hu : u ∈ shifts m n r p δ)
    (h₁ : r + ‖d‖ ≤ s) (h₂ : r + ‖d + u‖ ≤ s) :
    Translates m n s p d ↔ Translates m n s p (d + u) := by
  have hs (x : ℂ) (h : r + ‖x‖ ≤ s) : closedBall p r ⊆ closedBall (p + x) s := by
    intro y hy
    apply mem_closedBall.mpr
    exact (dist_triangle y p (p + x)).trans
      (add_le_add (mem_closedBall.mp hy) (show dist p (p + x) ≤ ‖x‖ by simp) |>.trans h)
  obtain ⟨_, ⟨t, b⟩, ⟨_, hf⟩, ⟨t', c⟩, ⟨_, hg⟩, he, h⟩ := hu
  change t = t' at he
  subst t'
  have ht : t ≠ 0 := norm_ne_zero_iff.mp
    ((norm_eq_one_of_pow_eq_one (hf.bounds hN).1 hN).trans_ne one_ne_zero)
  obtain ⟨v, hv, hv'⟩ := path_word hN (hf.mono (hs _ h₁))
  obtain ⟨w, hw, hw'⟩ := path_word hN (hg.mono (hs _ h₂))
  have eq (y) : point m n v y = point m n w (y + u) := by
    rw [hv', hw', h]
    dsimp only [offset]
    field_simp
    ring
  have hr := hw.reverse
  rw [← add_assoc, ← eq] at hr
  exact translate_iff (hr.append hv) (fun y ↦ by rw [point_append, eq, point_undo])

/-- No bound on the integer counts is required. The reserve covers
the final displacement and the sum of the generator lengths. -/
theorem translate_span (hN : m.lcm n ≠ 0) {T : Finset ℂ}
    (hT : (T : Set ℂ) ⊆ shifts m n r p δ) (hd : d ∈ span ℤ (T : Set ℂ))
    (hs : r + (‖d‖ + ∑ v ∈ T, ‖v‖) ≤ s) : Translates m n s p d := by
  refine mem_of_bounded_steps (P := {x | Translates m n s p x}) hd
    ⟨[], trivial, by simp [point]⟩ ?_
  exact fun u hu _ h₁ h₂ ↦ step hN (hT hu)
    ((add_le_add le_rfl h₁).trans hs) ((add_le_add le_rfl h₂).trans hs)

end TDCSG.CriticalRadius.Sturmian.QuarticTracks
