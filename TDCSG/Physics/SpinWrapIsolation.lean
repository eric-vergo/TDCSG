/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapCorrection
import TDCSG.Smoothing.Circle

/-!
# Isolating one site in a finite configuration

Move one test circle through the chosen site away from the finitely many
intersection points. Two nearby strict placements agree at all other sites.
-/

@[expose] public noncomputable section

open Metric Set Filter Topology Equiv
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t : ℝ} {x y d a : ℂ} {s : Word}

variable {F : Set ℂ} {q : ℝ}

private theorem arc {U : Set ℂ} {c : ℂ} (hr : 0 < r) (ho : IsOpen U)
    (hx : x ∈ U ∩ sphere c r) : (U ∩ sphere c r).Infinite := by
  have hd := mem_sphere.mp hx.2
  rw [dist_eq_norm] at hd
  have hn : x - c ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne hr.ne')
  let f : ℝ → ℂ := fun t ↦ c + (x - c) * (Circle.exp t : ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  let S := Icc (-(Real.pi / 2)) (Real.pi / 2) ∩ f ⁻¹' U
  have hs : S ∈ 𝓝 (0 : ℝ) := inter_mem (Icc_mem_nhds (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])) ((ho.preimage hf).mem_nhds (by simpa [f] using hx.1))
  have hi : InjOn f S := by
    intro t ht u hu he
    apply Circle.exp_injOn_Icc (by linarith [Real.pi_pos] :
      Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi) ht.1 hu.1
    exact Subtype.ext (mul_left_cancel₀ hn (add_left_cancel he))
  apply ((infinite_of_mem_nhds 0 hs).image hi).mono
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨ht.2, by rw [mem_sphere, dist_eq_norm]; simp [f, hd]⟩

/-- Access at a common smaller radius for every placement near the cut. -/
def Patch (m n : ℕ) (r t q : ℝ) (s : Word) (a : ℂ) : Prop :=
  25 ≤ t ∧ q < r - t ∧ dist a leftCenter = r ∧ ball a (2 * q) ⊆ ball rightCenter t ∧
    ball a (3 * q) ⊆ window m n r s

/-- Shrink a strict cut to a patch with common access and replay margins. -/
theorem Cut.patch (h : Cut m n r s a) (hr : 25 < r) :
    ∃ t q, 0 < q ∧ Patch m n r t q s a := by
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hr h.2.1)
  obtain ⟨ε, he, hw⟩ := Metric.mem_nhds_iff.mp (window_open.mem_nhds h.2.2)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp ht
  let q := min (r - t) (min (t - dist a rightCenter) ε) / 4
  have hq : 0 < q := by
    unfold q
    exact div_pos (lt_min (by linarith) (lt_min (by linarith) he)) (by norm_num)
  have hq' : q * 4 ≤ r - t ∧ q * 4 ≤ t - dist a rightCenter ∧ q * 4 ≤ ε := by
    rw [← le_min_iff, ← le_min_iff]; simp [q]
  refine ⟨t, q, hq, h₁.le, by linarith [hq'.1], h.1, ?_, ?_⟩
  · intro z hz
    rw [mem_ball] at hz ⊢
    linarith [hq'.2.1, dist_triangle z a rightCenter]
  · exact (ball_subset_ball (by linarith [hq'.2.2])).trans hw

private theorem opposite (hD : Dense (translations m n : Set ℂ)) (hr : 0 < r)
    (hF : F.Finite) (hx : x ∉ F) (U : Set ℂ) (hU : IsOpen U)
    (hu : (U ∩ sphere (leftCenter - x) r).Nonempty) :
    ∃ u ∈ U ∩ (translations m n : Set ℂ), ∃ v ∈ U ∩ (translations m n : Set ℂ),
      dist (x + u) leftCenter < r ∧ r < dist (x + v) leftCenter ∧
      ∀ z ∈ F, ∃ b : Bool, (if b then dist (z + u) leftCenter < r
        else r < dist (z + u) leftCenter) ∧ (if b then dist (z + v) leftCenter < r
        else r < dist (z + v) leftCenter) := by
  classical
  let c := leftCenter - x
  have he (z w : ℂ) : dist (z + w) leftCenter = dist w (leftCenter - z) := by
    rw [dist_eq_norm, dist_eq_norm, show z + w - leftCenter = w - (leftCenter - z) by ring]
  have hf : (⋃ z ∈ F, sphere c r ∩ sphere (leftCenter - z) r).Finite :=
    hF.biUnion fun z hz ↦ Smoothing.sphere_inter_sphere_finite
      (fun h ↦ hx ((show x = z from sub_right_injective h).symm ▸ hz)) _ _
  obtain ⟨w, ⟨hw, hw'⟩, hwF⟩ := (arc hr hU hu.choose_spec).exists_notMem_finite hf
  let B (z : ℂ) := decide (dist (z + w) leftCenter < r)
  let V (z : ℂ) := {p : ℂ | if B z then dist (z + p) leftCenter < r
    else r < dist (z + p) leftCenter}
  have hv (z : ℂ) : IsOpen (V z) := by
    have hc : Continuous fun p : ℂ ↦ dist (z + p) leftCenter := by fun_prop
    unfold V
    split_ifs
    · exact isOpen_lt hc continuous_const
    · exact isOpen_lt continuous_const hc
  have hwV : w ∈ U ∩ ⋂ z ∈ F, V z := by
    refine ⟨hw, mem_iInter₂.mpr fun z hz ↦ ?_⟩
    have hn : dist (z + w) leftCenter ≠ r := by
      rw [he]
      exact fun h ↦ hwF (mem_iUnion₂.mpr ⟨z, hz, hw', mem_sphere.mpr h⟩)
    rcases hn.lt_or_gt with h | h
    · simp [V, B, h]
    · simp [V, B, h.not_gt, h]
  have ho := hU.inter (hF.isOpen_biInter fun z _ ↦ hv z)
  have hi : w ∈ closure (ball c r) := by
    rw [closure_ball c hr.ne']
    exact sphere_subset_closedBall hw'
  have hext : w ∈ closure (closedBall c r)ᶜ := by
    apply frontier_subset_closure
    rwa [frontier_compl, frontier_closedBall c hr.ne']
  obtain ⟨u, ⟨⟨hu, hu'⟩, hiu⟩, htu⟩ := hD.inter_open_nonempty _
    (ho.inter isOpen_ball) (mem_closure_iff_nhds.mp hi _ (ho.mem_nhds hwV))
  obtain ⟨v, ⟨⟨hv, hv'⟩, hiv⟩, htv⟩ := hD.inter_open_nonempty _
    (ho.inter isClosed_closedBall.isOpen_compl)
    (mem_closure_iff_nhds.mp hext _ (ho.mem_nhds hwV))
  refine ⟨u, ⟨hu, htu⟩, v, ⟨hv, htv⟩, ?_, ?_,
    fun z hz ↦ ⟨B z, mem_iInter₂.mp hu' z hz, mem_iInter₂.mp hv' z hz⟩⟩
  · rw [he]; exact hiu
  · rw [he]; exact lt_of_not_ge (mem_closedBall.not.mp hiv)


/-- Move one fibre and leave every fibre on the forbidden set unchanged. -/
def Fixing (m n : ℕ) (r : ℝ) (F : Set ℂ) (x y : ℂ) : Prop :=
  ∃ w : Word, (∀ v, (eval m n r w).2 (frame x v) = frame y v) ∧
    ∀ z ∈ F, ∀ v, (eval m n r w).2 (frame z v) = frame z v

/-- Parameter for testing membership in the displacement subgroup. -/
def parameter (m : ℕ) (x y : ℂ) := (y - x) / ((root m)⁻¹ - 1)

private theorem placed (hD : Dense (translations m n : Set ℂ))
    (hp : Patch m n r t q s a) (hq : 0 < q)
    (hF : F.Finite) (hQ : F ⊆ ball 0 q) (hx : x ∈ ball 0 q) (hxF : x ∉ F) :
    ∃ u ∈ translations m n, ∃ v ∈ translations m n,
      u ∈ closedUnion t ∧ v ∈ closedUnion t ∧
      x ∈ branch m n r t s u true ∧ x ∈ branch m n r t s v false ∧
      ∀ z ∈ F, ∃ b, z ∈ branch m n r t s u b ∩ branch m n r t s v b := by
  obtain ⟨ht, hqt, ha, hu, hw⟩ := hp
  have hs : (ball a (2 * q) ∩ sphere (leftCenter - x) r).Nonempty := by
    refine ⟨a - x, ?_, by rwa [mem_sphere, dist_sub_right]⟩
    rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    rw [mem_ball, dist_zero_right] at hx
    linarith
  obtain ⟨u, ⟨h₁, htu⟩, v, ⟨h₂, htv⟩, hxu, hxv, h⟩ :=
    opposite hD (by linarith) hF hxF _ isOpen_ball hs
  have good {z w : ℂ} (hz : z ∈ ball 0 q) (hf : w ∈ ball a (2 * q)) :
      ‖z‖ < r - t ∧ z + w ∈ window m n r s := by
    rw [mem_ball, dist_zero_right] at hz
    refine ⟨hz.trans hqt, hw ?_⟩
    rw [mem_ball] at hf ⊢
    have h' := dist_triangle (z + w) w a
    rw [dist_eq_norm (z + w) w, add_sub_cancel_right] at h'
    linarith
  refine ⟨u, htu, v, htv, .inr (ball_subset_closedBall (hu h₁)),
    .inr (ball_subset_closedBall (hu h₂)), ⟨(good hx h₁).1, (good hx h₁).2, hxu⟩,
    ⟨(good hx h₂).1, (good hx h₂).2, hxv⟩, fun z hz ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := h z hz
  exact ⟨b, ⟨(good (hQ hz) h₁).1, (good (hQ hz) h₁).2, hb⟩,
    ⟨(good (hQ hz) h₂).1, (good (hQ hz) h₂).2, hb'⟩⟩

/-- A uniform neighbourhood for moving one of finitely many distinct sites. The
placements work on the entire neighbourhood, the word may depend on the pair. -/
theorem isolate (hm : 3 ≤ m) (hn : 3 ≤ n) (hl : root m ≠ 1)
    (hD : Dense (translations m n : Set ℂ)) (hp : Patch m n r t q s a) (hq : 0 < q)
    (hF : F.Finite) (hQ : F ⊆ ball 0 q) (hx : x ∈ ball 0 q) (hxF : x ∉ F) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x, x), parameter m p.1 p.2 ∈ translations m n →
      Fixing m n r F p.1 p.2 := by
  obtain ⟨u, hu, v, hv, huc, hvc, hxu, hxv, hf⟩ := placed hD hp hq hF hQ hx hxF
  let D (p : ℂ × ℂ) := parameter m p.1 p.2
  have hd : Continuous D := by unfold D parameter; fun_prop
  have he : D (x, x) = 0 := by simp [D, parameter]
  have hf' : ∀ᶠ p in 𝓝 (x, x), ∀ z ∈ F, ∃ b,
      z ∈ branch m n r t s u b ∩ branch m n r t s v b ∧
      z + gain m b * D p ∈ branch m n r t s u b ∩ branch m n r t s v b := by
    apply hF.eventually_all.mpr
    intro z hz
    obtain ⟨b, hb⟩ := hf z hz
    have h : Continuous fun p ↦ z + gain m b * D p := by fun_prop
    filter_upwards [(((branch_open b).inter (branch_open b)).preimage h).mem_nhds
      (show (x, x) ∈ _ from (by simpa [he] using hb :
        z + gain m b * D (x, x) ∈ branch m n r t s u b ∩ branch m n r t s v b))]
      with p h'
    exact ⟨b, hb, h'⟩
  have hh : Continuous fun p : ℂ × ℂ ↦ p.1 + gain m true * D p := by fun_prop
  have hx' : x + gain m true * D (x, x) ∈ branch m n r t s u true ∩ branch m n r t s v false :=
    by simpa [he] using And.intro hxu hxv
  filter_upwards [hf', ((branch_open true).preimage continuous_fst).mem_nhds
    (show (x, x) ∈ Prod.fst ⁻¹' branch m n r t s u true from hxu),
    ((branch_open false).preimage continuous_snd).mem_nhds
    (show (x, x) ∈ Prod.snd ⁻¹' branch m n r t s v false from hxv),
    (((branch_open true).inter (branch_open false)).preimage hh).mem_nhds hx',
    (isOpen_lt hd.norm (continuous_const (y := (1 : ℝ)))).mem_nhds
      (show ‖D (x, x)‖ < 1 by simp [he])] with p h h₁ h₂ h₃ h₄ hD'
  have htr : t < r := by linarith [hp.2.1]
  obtain ⟨w, hw⟩ := correction hm hn hp.1 htr hu huc (d := D p) hD' h₄.le s
  obtain ⟨w', hw'⟩ := correction hm hn hp.1 htr hv hvc (d := D p) hD' h₄.le s
  have hΔ : p.1 + (gain m true - 1) * D p = p.2 := by
    have hn' : (root m)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hl)
    simp [gain, D, parameter, mul_div_cancel₀ _ hn']
  have hj : p.2 + gain m false * D p = p.1 + gain m true * D p := by
    simp only [gain, ite_false, Bool.false_eq_true, ite_true] at hΔ ⊢
    linear_combination -hΔ
  refine ⟨undo w' ++ w, ?_, ?_⟩
  · intro f
    rw [eval_append, eval_undo, Prod.snd_mul, Prod.snd_inv, Perm.mul_apply, Perm.inv_eq_iff_eq,
      hw true p.1 h₁ h₃.1, hw' false p.2 h₂ (hj.symm ▸ h₃.2), hΔ]
    simp [gain]
  · intro z hz f
    obtain ⟨b, hb, hb'⟩ := h z hz
    rw [eval_append, eval_undo, Prod.snd_mul, Prod.snd_inv, Perm.mul_apply, Perm.inv_eq_iff_eq,
      hw b z hb.1 hb'.1, hw' b z hb.2 hb'.2]

end TDCSG.Physics.SpinWrap
