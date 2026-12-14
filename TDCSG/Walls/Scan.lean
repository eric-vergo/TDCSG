/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ScanBasic
public import TDCSG.Walls.UniformAccess
public import TDCSG.Walls.UniformSeparation
import TDCSG.Walls.SpinSites
import TDCSG.DiskUnion
import TDCSG.Family.RepeatWord
import TDCSG.Physics.Exterior
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The sharp fivefold threshold for predetermined returning scans

* `finite_scan_iff` characterizes the radii admitting a single returning word
  at each positive resolution on the whole closed disk union.
* `finite_routes` supplies a finite menu of actual words into any open patch.
-/

public section

open Metric Filter Topology Set TDCSG.CriticalRadius TDCSG.Family TDCSG.Continuation
  TDCSG.Supercritical

namespace TDCSG.Scan

variable {r : ℝ} {I : Type*} {U : Ultrafilter I} {x y : I → ℂ}

private theorem access (hr : necklaceRadius 5 ≤ r) (U : Ultrafilter I)
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r) :
    ∃ u, ∃ z ∈ openUnion r, (r = necklaceRadius 5 → z ∉ fiveNecklace) ∧
      Tendsto (fun i ↦ applyWord 5 r u (x i)) (U : Filter I) (𝓝 z) := by
  obtain ⟨g, z, hz, hn, ht⟩ := uniform_access_five hr U x hx
  obtain ⟨u, hu⟩ := exists_applyWord_eq g.property
  exact ⟨u, z, hz, hn, by simpa only [hu] using ht⟩

private theorem stays {p : ℂ} (hp : p ∈ closedUnion r) (w : List Letter) :
    applyWord 5 r w p ∈ closedUnion r := by
  induction w generalizing p with
  | nil => exact hp
  | cons l w ih => exact ih (apply_mem_diskUnion (l.perm_mem_GG 5 r) hp)

private theorem nearby {t : ℝ} {z : ℂ} {w : List Letter} {L : Filter I}
    (ht : t < r) (hw : WordValid 5 t w z z) (hx : Tendsto x L (𝓝 z)) :
    ∀ᶠ i in L, WordValid 5 r w (x i) (x i) := by
  filter_upwards [hx.eventually (ball_mem_nhds z (sub_pos.mpr ht))] with i hi
  have hl := mem_ball.mp hi
  rw [dist_eq_norm] at hl
  simpa only [add_sub_cancel] using (wordValid_add (v := x i - z) hw).mono
    (show t + ‖x i - z‖ ≤ r by linarith)

/-- Equal records eventually on every fixed word force asymptotic agreement,
with no assumption that either seed avoids centres or rim contacts. -/
theorem tendsto_dist_zero (hr : necklaceRadius 5 ≤ r)
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r)
    (hy : ∀ᶠ i in (U : Filter I), y i ∈ closedUnion r)
    (h : ∀ w, ∀ᶠ i in (U : Filter I), bits 5 r w (x i) = bits 5 r w (y i)) :
    Tendsto (fun i ↦ dist (x i) (y i)) (U : Filter I) (𝓝 0) := by
  obtain ⟨u, z, hz, hn, ht⟩ := access hr U hx
  obtain ⟨q, hq, hs⟩ := closedUnion_ultralimit U _ (hy.mono fun _ hi ↦ stays hi u)
  have he : z = q := by
    by_contra hne
    obtain ⟨t, htr, w, hw, hout⟩ := exists_strict_separator hr hz hn hq hne
    have hm := (Exterior.isometry_global 5 w).continuous.tendsto q |>.comp hs
    apply hout
    apply (isClosed_closedUnion r).mem_of_tendsto hm
    filter_upwards [nearby htr hw ht, h (u ++ w), hy] with i hv hb hi
    change globalWord 5 w (applyWord 5 r u (y i)) ∈ closedUnion r
    rw [← replay hv (bits_append_eq hb).2]
    exact stays (stays hi u) w
  simpa only [he, dist_self] using
    (ht.dist hs).congr' ((h u).mono fun _ hi ↦ dist_eq hi)

/-- A fixed word, returning globally, resolves the whole union at tolerance `ε`. -/
theorem finite_scan (hr : necklaceRadius 5 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, (∀ p, applyWord 5 r w p = p) ∧ ∀ p ∈ closedUnion r, ∀ q ∈ closedUnion r,
      bits 5 r w p = bits 5 r w q → dist p q < ε := by
  classical
  by_contra! hn
  choose p hp q hq he hd using fun F : Finset (List Letter) ↦
    hn (schedule F.toList) (apply_schedule 5 r F.toList)
  obtain ⟨U, hu⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (List Letter)))
  have ht := tendsto_dist_zero (U := U) hr (Eventually.of_forall hp)
    (Eventually.of_forall hq) fun w ↦ ((eventually_finset_mem_atTop w).filter_mono hu).mono
      fun F hf ↦ bits_of_schedule (he F) (Finset.mem_toList.mpr hf)
  obtain ⟨F, hF⟩ := (ht.eventually_lt_const hε).exists
  exact hF.not_ge (hd F)

/-- Below the threshold an entire open ball defeats every finite experiment. -/
theorem blind_ball (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ z : ℂ, ∃ δ > 0, ball z δ ⊆ openUnion r ∧
      ∀ p ∈ ball z δ, ∀ q ∈ ball z δ, ∀ w, bits 5 r w p = bits 5 r w q := by
  rw [← superRadius_five_eq_necklaceRadius] at hlt
  obtain ⟨z, δ, hd, hb, -, he⟩ := (exists_spinSites_ball_iff five_admissible hr).mpr hlt
  exact ⟨z, δ, hd, hb, fun p hp q hq ↦ bits_eq_of_signature (he p hp q hq)⟩

/-- The exact threshold for uniform localization from one predetermined
returning membership record at every positive resolution. -/
theorem finite_scan_iff (hr : 0 < r) :
    (∀ ε > (0 : ℝ), ∃ w, (∀ p, applyWord 5 r w p = p) ∧
      ∀ p ∈ closedUnion r, ∀ q ∈ closedUnion r, bits 5 r w p = bits 5 r w q →
        dist p q < ε) ↔ necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ finite_scan h⟩
  by_contra! hlt
  obtain ⟨z, δ, hd, hb, he⟩ := blind_ball hr hlt
  obtain ⟨p, hp, q, hq, hne⟩ := (infinite_of_mem_nhds z (ball_mem_nhds z hd)).nontrivial
  obtain ⟨w, -, hw⟩ := h _ (dist_pos.mpr hne)
  have hs := hb.trans (openUnion_subset_closedUnion r)
  exact lt_irrefl _ (hw p (hs hp) q (hs hq) (he p hp q hq w))

/-- A finite choice of routes into an arbitrary open patch. The routes themselves
act by the closed-disk rules, even at the necklace endpoint. -/
theorem finite_routes (hr : necklaceRadius 5 ≤ r) {V : Set ℂ} (ho : IsOpen V)
    (hv : (V ∩ openUnion r).Nonempty) :
    ∃ F : Finset (List Letter), ∀ p ∈ closedUnion r, ∃ u ∈ F, applyWord 5 r u p ∈ V := by
  classical
  by_contra! h
  choose p hp hn using h
  obtain ⟨U, hu⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (List Letter)))
  obtain ⟨u, z, hz, he, ht⟩ := access hr U (Eventually.of_forall hp)
  have hd := (Five.dense_translations z).inter_of_isOpen_right
    (fiveNecklace_finite.countable.dense_compl ℝ) fiveNecklace_finite.isClosed.isOpen_compl
  obtain ⟨q, ⟨⟨w, hw⟩, hq⟩, hV, hm⟩ :=
    hd.exists_mem_open (ho.inter (isOpen_ball.union isOpen_ball)) hv
  have hrad : superRadius 5 5 < r ∨ (5 = 5 ∧ r = necklaceRadius 5) := by
    rw [superRadius_five_eq_necklaceRadius]
    exact hr.lt_or_eq.imp_right fun h' ↦ ⟨rfl, h'.symm⟩
  obtain ⟨t, htr, v, hglob, hwv⟩ := strict_of_supercritical_endpoints five_admissible hrad
    (g := fun x ↦ x + (q - z)) ⟨w, funext hw⟩ hz (by simpa using (show q ∈ openUnion r from hm))
    (fun _ ↦ he) (fun _ _ ↦ by simpa using hq)
  have hs := (Exterior.isometry_global 5 v).continuous.tendsto z |>.comp ht
  have hi : globalWord 5 v z ∈ V := by rw [hglob]; simpa
  obtain ⟨F, hF, hvF, hiF⟩ := (((eventually_finset_mem_atTop (u ++ v)).filter_mono hu).and
    ((nearby htr hwv ht).and (hs.eventually (ho.eventually_mem hi)))).exists
  apply hn F _ hF
  rw [applyWord_append, replay hvF rfl]
  exact hiF

end TDCSG.Scan

end
