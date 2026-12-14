/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FrontierDirection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology

/-!
# Extending frontier segments to chords

Two independent directions would fill a neighborhood, contradicting empty interior.
Along a fixed line, the parameters giving a segment in the frontier are therefore
relatively closed as well as open within a disk.
-/

public section

open Complex Filter Metric Set Topology

namespace TDCSG.Supercritical

variable {F : Set ℂ} {x y u v : ℂ} {d s : ℝ}

/-- Every line segment at a point of a patch is parallel to the patch direction. -/
private theorem parallel_to_patch (hF : interior F = ∅) (hu : u ≠ 0)
    (hpatch : ∀ z ∈ F ∩ ball x d, ∀ t : ℝ, |t| < d → z + t • u ∈ F)
    (hy : y ∈ ball x d) (hv : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ F) :
    ∃ a : ℝ, v = a • u := by
  by_cases h : (v / u).im = 0
  · have he : ((v / u).re : ℂ) = v / u := by simpa [h] using re_add_im (v / u)
    exact ⟨(v / u).re, by rw [real_smul, he, div_mul_cancel₀ _ hu]⟩
  let b (z : ℂ) := ((z - y) / u).im / (v / u).im
  let a (z : ℂ) := ((z - y) / u).re - b z * (v / u).re
  have coord (z : ℂ) : y + b z • v + a z • u = z := by
    have he : (b z : ℂ) * (v / u) + a z = (z - y) / u := by
      apply Complex.ext
      · simp [a]
      · simp [b, div_mul_cancel₀ _ h]
    have hm := congrArg (· * u) he
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu] at hm
    rw [add_assoc, real_smul, real_smul, hm, add_sub_cancel]
  have hb : Tendsto b (𝓝 y) (𝓝 0) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b] using hc.tendsto y
  have ha : Tendsto a (𝓝 y) (𝓝 0) := by
    have hc : Continuous a := by unfold a b; fun_prop
    simpa [a, b] using hc.tendsto y
  have hb' : Tendsto (fun z ↦ y + b z • v) (𝓝 y) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (hb.smul (tendsto_const_nhds (x := v)))
  have hd := (dist_nonneg.trans_lt (mem_ball.mp hy))
  have hmem : y ∈ interior F := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hb.eventually hv, hb' (isOpen_ball.mem_nhds hy),
      ha (ball_mem_nhds 0 hd)] with z hz hz' hz''
    have hza : |a z| < d := by simpa [mem_ball] using hz''
    exact coord z ▸ hpatch _ ⟨hz, hz'⟩ _ hza
  exact (hF ▸ hmem : y ∈ (∅ : Set ℂ)).elim

/-- Local parallel segments through all nearby points of a set. -/
@[expose] def HasLinePatch (F : Set ℂ) (x : ℂ) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ∃ δ > (0 : ℝ), ∀ y ∈ F ∩ ball x δ,
    ∀ t : ℝ, |t| < δ → y + t • u ∈ F

theorem HasLinePatch.parallel (h : HasLinePatch F x) (hempty : interior F = ∅)
    {w : ℂ} (hv : v ≠ 0) (hv' : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ F)
    (hw' : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F) : ∃ a : ℝ, w = a • v := by
  obtain ⟨u, hu, d, hd, hpatch⟩ := h
  obtain ⟨a, rfl⟩ := parallel_to_patch hempty hu hpatch (mem_ball_self hd) hv'
  obtain ⟨b, rfl⟩ := parallel_to_patch hempty hu hpatch (mem_ball_self hd) hw'
  have ha : a ≠ 0 := by rintro rfl; simp at hv
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩

/-- Continue a segment along any connected set of parameters carrying local
line patches, including endpoints of the chosen parameter interval. -/
theorem extend_local_line {J : Set ℝ} (hclosed : IsClosed F) (hempty : interior F = ∅)
    (hconn : IsPreconnected J) (hj : 0 ∈ J) (hl : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ F)
    (hdir : ∀ t ∈ J, HasLinePatch F (x + t • v)) :
    J ⊆ interior ((fun t : ℝ ↦ x + t • v) ⁻¹' F) := by
  let f (t : ℝ) := x + t • v
  have hf : Continuous f := by unfold f; fun_prop
  apply hconn.subset_of_closure_inter_subset isOpen_interior
    ⟨0, hj, mem_interior_iff_mem_nhds.mpr hl⟩
  rintro t ⟨ht, htc⟩
  have htF : f t ∈ F := closure_minimal interior_subset (hclosed.preimage hf) ht
  obtain ⟨w, hw, e, he, hline⟩ := hdir t htc
  obtain ⟨q, hq, hq'⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
    (hf.tendsto t |>.eventually (ball_mem_nhds (f t) he))).exists
  have hqline : ∀ᶠ a : ℝ in 𝓝 0, f q + a • v ∈ F := by
    have hq₀ : Tendsto (fun a : ℝ ↦ q + a) (𝓝 0) (𝓝 q) := by
      have hcont : Continuous (fun a : ℝ ↦ q + a) := by fun_prop
      simpa using hcont.tendsto 0
    filter_upwards [hq₀ (mem_interior_iff_mem_nhds.mp hq)] with a ha
    change f (q + a) ∈ F at ha
    simpa only [f, add_smul, add_assoc] using ha
  obtain ⟨b, hb⟩ := parallel_to_patch hempty hw hline hq' hqline
  have hbt : Tendsto (fun a : ℝ ↦ (a - t) * b) (𝓝 t) (𝓝 0) := by
    have ht' : Continuous (fun a : ℝ ↦ (a - t) * b) := by fun_prop
    simpa using ht'.tendsto t
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hbt (ball_mem_nhds 0 he)] with a ha
  have heq : f a = f t + ((a - t) * b) • w := by
    rw [mul_smul, ← hb, sub_smul]
    unfold f
    abel
  change f a ∈ F
  rw [heq]
  exact hline _ ⟨htF, mem_ball_self he⟩ _ (by simpa [mem_ball] using ha)

variable {m n : ℕ} {r : ℝ}

/-- Through a frontier point inside the open union there is at most one line direction. -/
theorem frontier_parallel (h : Admissible m n) (hr : 2 ≤ r) (hrs : r < s)
    (hall : AllInfinite m n r (closedUnion r)) (p : ℂ) :
    ∀ x ∈ frontier (closure (orbit m n s s p)) ∩ openUnion s, ∀ v w : ℂ, v ≠ 0 → w ≠ 0 →
      (∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ frontier (closure (orbit m n s s p))) →
      (∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ frontier (closure (orbit m n s s p))) →
      ∃ a : ℝ, w = a • v := by
  rintro x ⟨-, hx⟩ v w hv - hv' hw'
  have hline : HasLinePatch (frontier (closure (orbit m n s s p))) x :=
    frontier_direction h hr hrs hall p hx
  exact hline.parallel (interior_frontier isClosed_closure) hv hv' hw'

/-- A local segment continues to the ends of the chord in either disk. -/
theorem frontier_chord (h : Admissible m n) (hr : 2 ≤ r) (hrs : r < s)
    (hall : AllInfinite m n r (closedUnion r)) (p : ℂ) :
    ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      ∀ x ∈ frontier (closure (orbit m n s s p)) ∩ ball c s,
      ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, x + t • v ∈ ball c s →
        x + t • v ∈ frontier (closure (orbit m n s s p)) := by
  rintro c hc x ⟨hx, hxc⟩
  have hc' : ball c s ⊆ openUnion s := by
    rcases hc with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  obtain ⟨v, hv, d, hd, hpatch⟩ := frontier_direction h hr hrs hall p (hc' hxc)
  refine ⟨v, hv, ?_⟩
  let f (t : ℝ) := x + t • v
  let F := frontier (closure (orbit m n s s p))
  let U := interior (f ⁻¹' F)
  have hf : Continuous f := by unfold f; fun_prop
  have hconn : IsPreconnected (f ⁻¹' ball c s) :=
    (((convex_ball c s).translate_preimage_right x).linear_preimage
      (LinearMap.toSpanSingleton ℝ ℂ v)).isPreconnected
  have h₀ : (0 : ℝ) ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ball_mem_nhds (0 : ℝ) hd] with t ht
    exact hpatch x ⟨hx, mem_ball_self hd⟩ t (by simpa [mem_ball] using ht)
  have hdir (t : ℝ) (ht : t ∈ f ⁻¹' ball c s) : HasLinePatch F (f t) :=
    frontier_direction h hr hrs hall p (hc' ht)
  have he := extend_local_line isClosed_frontier (interior_frontier isClosed_closure) hconn
    (show 0 ∈ f ⁻¹' ball c s by simpa [f]) (mem_interior_iff_mem_nhds.mp h₀) hdir
  exact fun _ ht ↦ (interior_subset (s := f ⁻¹' F)) (he ht)

end TDCSG.Supercritical
