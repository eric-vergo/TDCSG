/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorProgram
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Exposed exterior cuts

A test circle meeting the open all-active region contributes an arc of discontinuities
to the physical action through that test, for positive radius and order at least two.
Every strict norm record exposes such a contact. An unbounded path therefore produces
infinitely many distinct visible circles, even allowing for the intervening tests.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ} {w : List Letter} {l : Letter} {x : ℂ}

theorem factor_ne_one (hn : 1 < n) (l : Letter) : l.factor n ≠ 1 := by
  have h := Complex.isPrimitiveRoot_exp n (by omega)
  cases l <;> simp only [Letter.factor, Complex.exp_neg] <;>
    first | exact h.ne_one hn | exact h.inv.ne_one hn

/-- At an exposed contact the new all-active region and the strictly inactive side
both accumulate. -/
theorem contact_sides (hr : 0 < r) (hx : Active n r w x)
    (hc : dist x (pull n w l) = r) :
    x ∈ frontier {z | Active n r (w ++ [l]) z} ∧
    x ∈ closure {z | Active n r w z ∧ dist z (pull n w l) < r} := by
  have h : x ∈ frontier (closedBall (pull n w l) r)ᶜ := by
    rwa [frontier_compl, frontier_closedBall _ hr.ne', mem_sphere]
  have he : {z | Active n r (w ++ [l]) z} =
      {z | Active n r w z} ∩ (closedBall (pull n w l) r)ᶜ := by
    ext z
    simp [active_snoc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [he]
    exact (isOpen_active n r w).inter_closure ⟨hx, h.1⟩
  · intro hi
    exact lt_irrefl r (hc ▸ ((active_snoc n r w l x).mp (interior_subset hi)).2)
  · apply (isOpen_active n r w).inter_closure (t := ball (pull n w l) r)
    rw [closure_ball _ hr.ne']
    exact ⟨hx, mem_closedBall.mpr hc.le⟩

/-- A genuine jump of the physical prefix action, even though all earlier tests
remain strictly exterior in a neighbourhood. -/
theorem discontinuous_snoc (hn : 1 < n) (hr : 0 < r) (hx : Active n r w x)
    (hc : dist x (pull n w l) = r) : ¬ ContinuousAt (run n r (w ++ [l])) x := by
  have hf := mem_closure_iff_frequently.mp (contact_sides hr hx hc).1.1
  rw [dist_pull] at hc
  have hd : globalWord n w x - l.center ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp (hc.symm ▸ hr))
  have hne : run n r (w ++ [l]) x ≠ globalWord n (w ++ [l]) x := by
    rw [run_append, hx.run_eq, run, run, step, ite_eq_right (not_lt.mpr hc.le),
      Family.globalWord_append, globalWord, globalWord, Letter.glob]
    intro he
    apply factor_ne_one hn l
    apply mul_right_cancel₀ hd
    rw [one_mul]
    exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans he.symm)
  intro h
  have ht := (h.sub (isometry_global n (w ++ [l])).continuous.continuousAt).eventually_ne
    (sub_ne_zero.mpr hne)
  obtain ⟨z, hz, hz'⟩ := (hf.and_eventually ht).exists
  exact hz' (sub_eq_zero.mpr (Active.run_eq hz))

/-- An open neighbourhood of a contact gives a whole exposed portion of the circle. -/
theorem exposed_arc (hn : 1 < n) (hr : 0 < r) (hx : Active n r w x)
    (hc : dist x (pull n w l) = r) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∩ sphere (pull n w l) r ∧
      ∀ z ∈ U ∩ sphere (pull n w l) r, Active n r w z ∧
        z ∈ frontier {y | Active n r (w ++ [l]) y} ∧
        ¬ ContinuousAt (run n r (w ++ [l])) z :=
  ⟨_, isOpen_active n r w, ⟨hx, hc⟩, fun _ hz ↦
    ⟨hz.1, (contact_sides hr hz.1 (mem_sphere.mp hz.2)).1,
      discontinuous_snoc hn hr hz.1 (mem_sphere.mp hz.2)⟩⟩

/-- The outward radial point escapes all previous obstacles at a new norm record. -/
theorem record_contact (hr : 0 < r) (hp : 0 < ‖pull n w l‖)
    (h : ∀ c ∈ walls n w, ‖c‖ < ‖pull n w l‖) :
    ∃ x, Active n r w x ∧ dist x (pull n w l) = r ∧ ‖x‖ = ‖pull n w l‖ + r := by
  let p := pull n w l
  let s := r / ‖p‖
  have hs : 0 < s := div_pos hr hp
  have he : s * ‖p‖ = r := div_mul_cancel₀ _ hp.ne'
  have hx : ‖(1 + s) • p‖ = ‖p‖ + r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, he]
  refine ⟨(1 + s) • p, active_iff.mpr fun c hc ↦ ?_, ?_, hx⟩
  · rw [dist_eq_norm]
    apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
    rw [hx]
    exact lt_sub_iff_add_lt.mpr (by rw [add_comm r]; exact add_lt_add_left (h c hc) _)
  · change dist _ p = r
    rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le, he]

private theorem first_crossing (B : ℝ) {c : ℂ} (hc : c ∈ walls n w) (hb : B < ‖c‖) :
    ∃ u l v, w = u ++ l :: v ∧ B < ‖pull n u l‖ ∧ ∀ d ∈ walls n u, ‖d‖ ≤ B := by
  induction w using List.reverseRecOn generalizing c with
  | nil => simp at hc
  | append_singleton w l ih =>
    by_cases h : ∀ d ∈ walls n w, ‖d‖ ≤ B
    · rw [walls_snoc] at hc
      rcases hc with rfl | hc
      · exact ⟨w, l, [], rfl, hb, h⟩
      · exact (hb.not_ge (h c hc)).elim
    · push Not at h
      obtain ⟨d, hd, hd'⟩ := h
      obtain ⟨u, i, v, rfl, hi⟩ := ih hd hd'
      exact ⟨u, i, v ++ [l], by simp, hi⟩

/-- Visible test centres of a family of prefixes. The discontinuity is measured
immediately after the indicated test. -/
def Cuts (n : ℕ) (r : ℝ) (W : ℕ → List Letter) : Set ℂ :=
  {c | ∃ k u l v x, W k = u ++ l :: v ∧ pull n u l = c ∧
    Active n r u x ∧ dist x c = r ∧ ¬ ContinuousAt (run n r (u ++ [l])) x}

/-- For any family of words, unbounded test centres force infinitely many exposed
circles among the prefixes. The words need not come from a programmed path. -/
theorem infinite_cuts (hn : 1 < n) (hr : 0 < r) {W : ℕ → List Letter}
    (hu : ∀ B : ℝ, ∃ k, ∃ c ∈ walls n (W k), B < ‖c‖) : (Cuts n r W).Infinite := by
  intro h
  obtain ⟨B, hB⟩ := (h.image (‖·‖)).bddAbove
  obtain ⟨k, c, hm, hk⟩ := hu (max 0 B)
  obtain ⟨u, l, t, ht, hb, hu⟩ := first_crossing _ hm hk
  obtain ⟨x, hx, hc, -⟩ := record_contact hr ((le_max_left ..).trans_lt hb)
    (fun d hd ↦ (hu d hd).trans_lt hb)
  have hm' : pull n u l ∈ Cuts n r W :=
    ⟨k, u, l, t, x, ht, rfl, hx, hc, discontinuous_snoc hn hr hx hc⟩
  exact hb.not_ge ((hB (mem_image_of_mem _ hm')).trans (le_max_right ..))

/-- Unbounded vertices force infinitely many genuinely visible cuts.
The first test beyond a given threshold may be an intermediate right test. -/
theorem unbounded_cuts (hn : 1 < n) (hr : 0 < r) {p : ℕ → ℂ} {W : ℕ → List Letter}
    (hW : Programs n p W) (hp : ∀ B : ℝ, ∃ k, B < ‖p k‖) : (Cuts n r W).Infinite := by
  apply infinite_cuts hn hr
  intro B
  obtain ⟨k, hk⟩ := hp B
  obtain ⟨v, hv⟩ := hW.test k
  exact ⟨k + 1, p k, ⟨W k, .a, v, by simpa using hv.symm, hW.2.1 k⟩, hk⟩

end TDCSG.Exterior

end
