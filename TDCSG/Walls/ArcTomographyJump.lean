/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ArcTomographyCut
import TDCSG.Smoothing.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Indicator

/-!
# Reading the boundary jump from dense samples

A displacement on the selected circle avoids all other circles from the
countable support, except coincident ones. The two one-sided samples give
the convolution of the radius slice with the mask of active centres.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.Walls.ArcTomography

variable {ι : Type*} {r : ι → ℝ} {δ c : ι → ℂ} {s : ℝ}

/-- Total coefficient of all rows with the prescribed radius and offset. -/
noncomputable def slice (r : ι → ℝ) (δ c : ι → ℂ) (s : ℝ) (y : ℂ) : ℂ :=
  ∑' i : (fun i ↦ (r i, δ i)) ⁻¹' {(s, y)}, c i

theorem summable_slice (r : ι → ℝ) (δ : ι → ℂ) (hc : Summable c) (s : ℝ) :
    Summable (slice r δ c s) :=
  (hc.hasSum.tsum_fiberwise (fun i ↦ (r i, δ i))).summable.prod_factor s

theorem slice_eq (hinj : Function.Injective (fun i ↦ (r i, δ i))) (c : ι → ℂ) (i : ι) :
    slice r δ c (r i) (δ i) = c i := by
  rw [slice, tsum_subtype, tsum_eq_single i]
  · exact indicator_of_mem rfl _
  intro j hji
  exact indicator_of_notMem (fun h ↦ hji (hinj h)) _

theorem sum_slice_eq (r : ι → ℝ) (δ : ι → ℂ) (hc : Summable c) (s : ℝ)
    (z : ℂ) (A : Finset ℂ) :
    ∑ a ∈ A, slice r δ c s (z - a) =
      ∑' i, if r i = s ∧ z - δ i ∈ A then c i else 0 := by
  let F (a : ℂ) := ((fun i ↦ (r i, δ i)) ⁻¹' {(s, z - a)}).indicator c
  have hF (a) (_ : a ∈ A) : Summable (F a) := hc.indicator _
  simp only [slice, tsum_subtype]
  rw [← Summable.tsum_finsetSum hF]
  refine tsum_congr fun i ↦ ?_
  have he (a : ℂ) : δ i = z - a ↔ z - δ i = a := by
    rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm]
  by_cases h : r i = s
  · simp only [F, indicator, mem_preimage, mem_singleton_iff, Prod.mk.injEq, h, he, true_and]
    exact Finset.sum_ite_eq A (z - δ i) (fun _ ↦ c i)
  · simp [F, h]

/-- A translated window contributes its coefficient when the site is occupied. -/
noncomputable def measurement (K : ℝ → Set ℂ) (r : ι → ℝ) (δ c : ι → ℂ) (x : ℂ) : ℂ :=
  ∑' i, (K (r i)).indicator (fun _ ↦ c i) (x - δ i)

theorem summable_measurement (K : ℝ → Set ℂ) (r : ι → ℝ) (δ : ι → ℂ)
    (hc : Summable c) (x : ℂ) :
    Summable fun i ↦ (K (r i)).indicator (fun _ ↦ c i) (x - δ i) :=
  hc.norm.of_norm_bounded fun _ ↦ norm_indicator_le_norm_self _ _

private theorem avoid_crossings (r : ι → ℝ) (δ : ι → ℂ) (hc : Summable c)
    (C : ℝ → Finset ℂ) (z : ℂ) {V : Set ℂ} (hv : ¬ V.Countable) (hs : ∀ v ∈ V, ‖v‖ = s) :
    ∃ v ∈ V, ∀ i, c i ≠ 0 → ∀ b ∈ C (r i),
      dist (z + v - δ i) b = r i → b = z - δ i ∧ r i = s := by
  let bad (i : ι) (b : ℂ) :=
    {v : ℂ | ‖v‖ = s ∧ dist (z + v - δ i) b = r i ∧ b ≠ z - δ i}
  have hb (i : ι) (b : ℂ) : (bad i b).Countable := by
    by_cases he : b = z - δ i
    · simp [bad, he]
    have hn : (0 : ℂ) ≠ b - (z - δ i) := (sub_ne_zero.mpr he).symm
    apply (Smoothing.sphere_inter_sphere_finite hn s (r i)).countable.mono
    rintro v ⟨h, h', -⟩
    refine ⟨by simpa using h, ?_⟩
    rw [mem_sphere, dist_eq_norm, show v - (b - (z - δ i)) = z + v - δ i - b by abel]
    rwa [dist_eq_norm] at h'
  have hb' : (⋃ i ∈ Function.support c, ⋃ b ∈ (C (r i) : Set ℂ), bad i b).Countable :=
    hc.countable_support.biUnion fun i _ ↦
      (C (r i)).finite_toSet.countable.biUnion fun b _ ↦ hb i b
  obtain ⟨v, hV, hn⟩ := not_subset.mp (fun h ↦ hv (hb'.mono h))
  refine ⟨v, hV, fun i hi b hbc he ↦ ?_⟩
  have he' : b = z - δ i := by
    by_contra h
    exact hn (mem_iUnion₂.mpr ⟨i, hi, mem_iUnion₂.mpr ⟨b, hbc, hs v hV, he, h⟩⟩)
  refine ⟨he', ?_⟩
  rw [← he, he', dist_eq_norm, show z + v - δ i - (z - δ i) = v by abel]
  exact hs v hV

private theorem dense_sequences {D : Set ℂ} (hd : Dense D) (z : ℂ) {v : ℂ}
    (hv : ‖v‖ = s) (hs : 0 < s) :
    ∃ p q : ℕ → ℂ, (∀ n, p n ∈ D ∧ q n ∈ D) ∧
      Tendsto p atTop (𝓝 (z + v)) ∧ Tendsto q atTop (𝓝 (z + v)) ∧
      ∀ n, dist (p n) z < s ∧ s < dist (q n) z := by
  have h (U : Set ℂ) (ho : IsOpen U) (hu : z + v ∈ closure U) :
      ∃ p : ℕ → ℂ, (∀ n, p n ∈ D ∩ U) ∧ Tendsto p atTop (𝓝 (z + v)) := by
    apply mem_closure_iff_seq_limit.mp
    exact closure_minimal (fun x hx ↦ ho.closure_inter ⟨hd x, hx⟩) isClosed_closure hu
  have he : dist (z + v) z = s := by simpa [dist_eq_norm] using hv
  obtain ⟨p, hp, hp'⟩ := h (ball z s) isOpen_ball (by
    rw [closure_ball z hs.ne', mem_closedBall]; exact he.le)
  obtain ⟨q, hq, hq'⟩ := h (closedBall z s)ᶜ isClosed_closedBall.isOpen_compl (by
    rw [closure_compl, interior_closedBall z hs.ne']
    exact fun h ↦ he.not_lt (mem_ball.mp h))
  exact ⟨p, q, fun n ↦ ⟨(hp n).1, (hq n).1⟩, hp', hq', fun n ↦
    ⟨(hp n).2, lt_of_not_ge (fun h ↦ (hq n).2 h)⟩⟩

private theorem row_jump {K : ℝ → Set ℂ} {C : ℝ → Finset ℂ} {t : ℝ}
    {y z v : ℂ} {A : Finset ℂ} {p q : ℕ → ℂ}
    (ht : DiskCut (K t) t (C t)) (hA : ∀ a, a ∈ A ↔ a ∈ C s ∧ a + v ∈ frontier (K s))
    (hsolo : ∀ b ∈ C t, dist (z + v - y) b = t → b = z - y ∧ t = s)
    (hp : Tendsto p atTop (𝓝 (z + v))) (hq : Tendsto q atTop (𝓝 (z + v)))
    (hside : ∀ n, dist (p n) z < s ∧ s < dist (q n) z) (d : ℂ) :
    Tendsto (fun n ↦ (K t).indicator (fun _ ↦ d) (p n - y) -
      (K t).indicator (fun _ ↦ d) (q n - y)) atTop (𝓝 (if t = s ∧ z - y ∈ A then d else 0)) := by
  have he : z - y + v = z + v - y := by abel
  by_cases hb : z + v - y ∈ frontier (K t)
  · obtain ⟨b, hbc, hbt⟩ := ht.exists_contact hb
    obtain ⟨rfl, rfl⟩ := hsolo b hbc hbt
    have ha := (hA (z - y)).mpr ⟨hbc, he.symm ▸ hb⟩
    rw [ite_eq_left ⟨rfl, ha⟩]
    have hl := ht.locally_disk (a := z - y) hb fun b hbc he' ↦ (hsolo b hbc he').1
    apply tendsto_const_nhds.congr'
    filter_upwards [(hp.sub_const y).eventually hl, (hq.sub_const y).eventually hl]
      with n hpn hqn
    have hi := hpn.mpr (by simpa only [dist_sub_right] using (hside n).1.le)
    have ho : q n - y ∉ K t := fun h ↦
      (hside n).2.not_ge (by simpa only [dist_sub_right] using hqn.mp h)
    rw [indicator_of_mem hi, indicator_of_notMem ho, sub_zero]
  · have hn : ¬ (t = s ∧ z - y ∈ A) := by
      rintro ⟨rfl, ha⟩
      exact hb (he ▸ ((hA _).mp ha).2)
    rw [ite_eq_right hn]
    have hcont : ContinuousAt ((K t).indicator fun _ ↦ d) (z + v - y) :=
      continuousOn_const.continuousAt_indicator hb
    simpa only [sub_self, Function.comp_apply] using
      (hcont.tendsto.comp (hp.sub_const y)).sub (hcont.tendsto.comp (hq.sub_const y))

/-- For a family of finite monotone disk formulas the mask depends only on the
selected window and its test centres. The same mask works at every translation
for any summable mixture, sampled on any dense set. -/
theorem exists_mask_limit (K : ℝ → Set ℂ) (C : ℝ → Finset ℂ) (hs : 0 < s)
    (hcut : DiskCut (K s) s (C s)) (hi : (interior (K s)).Nonempty) (ho : (K s)ᶜ.Nonempty) :
    ∃ A : Finset ℂ, A.Nonempty ∧ A ⊆ C s ∧
      ∀ (r : ι → ℝ) (δ c : ι → ℂ), (∀ i, DiskCut (K (r i)) (r i) (C (r i))) →
        Summable c → ∀ D : Set ℂ, Dense D → ∀ z : ℂ,
          ∃ v : ℂ, ‖v‖ = s ∧ ∃ p q : ℕ → ℂ, (∀ n, p n ∈ D ∧ q n ∈ D) ∧
            Tendsto p atTop (𝓝 (z + v)) ∧ Tendsto q atTop (𝓝 (z + v)) ∧
            (∀ n, dist (p n) z < s ∧ s < dist (q n) z) ∧
            Tendsto (fun n ↦ measurement K r δ c (p n) - measurement K r δ c (q n))
              atTop (𝓝 (∑ a ∈ A, slice r δ c s (z - a))) := by
  obtain ⟨A, ha, hsub, hv⟩ := hcut.exists_mask hi ho
  refine ⟨A, ha, hsub, ?_⟩
  intro r δ c hK hc D hd z
  obtain ⟨v, ⟨hvs, hA⟩, hsolo⟩ := avoid_crossings r δ hc C z hv (s := s) (fun _ h ↦ h.1)
  obtain ⟨p, q, hD, hp, hq, hside⟩ := dense_sequences hd z hvs hs
  refine ⟨v, hvs, p, q, hD, hp, hq, hside, ?_⟩
  rw [sum_slice_eq r δ hc]
  simp only [measurement, ← (summable_measurement K r δ hc _).tsum_sub
    (summable_measurement K r δ hc _)]
  refine tendsto_tsum_of_dominated_convergence (hc.norm.add hc.norm) (fun i ↦ ?_) ?_
  · by_cases h : c i = 0
    · simp [h]
    exact row_jump (hK i) hA (hsolo i h) hp hq hside _
  · exact Eventually.of_forall fun n i ↦ (norm_sub_le ..).trans
      (add_le_add (norm_indicator_le_norm_self _ _) (norm_indicator_le_norm_self _ _))

end TDCSG.Walls.ArcTomography
