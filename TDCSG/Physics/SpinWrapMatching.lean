/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapIsolation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Finite matching inside a ball

Connect small corrections in the punctured ball. Hold one temporary site
fixed while recursively matching all others, then release it.
-/

@[expose] public noncomputable section

open Metric Set Filter Topology Equiv
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t : ℝ} {x y d a : ℂ} {s : Word}

variable {F : Set ℂ} {q : ℝ} {z : ℂ}

private theorem punctured (hq : 0 < q) (hs : F.Finite) :
    IsPreconnected (ball 0 q \ F) := by
  let e : OpenPartialHomeomorph ℂ ℂ := .univBall 0 q
  have he : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = ball 0 q := OpenPartialHomeomorph.univBall_target _ hq
  have hi : Function.Injective e := injOn_univ.mp (he ▸ e.injOn)
  have h := (hs.preimage hi.injOn).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have him : e '' (e ⁻¹' F)ᶜ = ball 0 q \ F := by
    rw [← ht]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.map_source (he.symm.subset (mem_univ y)), hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨e.symm x, fun h ↦ hx' ((e.right_inv hx) ▸ (show e (e.symm x) ∈ F from h)),
        e.right_inv hx⟩
  rw [← him]
  exact h.isPreconnected.image _ (OpenPartialHomeomorph.continuous_univBall 0 q).continuousOn

/-- Concatenation preserves the stationary fibres. -/
theorem Fixing.trans (h : Fixing m n r F x y) (h' : Fixing m n r F y z) :
    Fixing m n r F x z := by
  obtain ⟨u, hu, hfu⟩ := h
  obtain ⟨v, hv, hfv⟩ := h'
  exact ⟨v ++ u, fun f ↦ by simp [hu, hv], fun w hw f ↦ by simp [hfu w hw, hfv w hw]⟩

/-- Literal inversion preserves the stationary fibres. -/
theorem Fixing.symm (h : Fixing m n r F x y) : Fixing m n r F y x := by
  obtain ⟨u, hu, hfu⟩ := h
  refine ⟨undo u, fun f ↦ ?_, fun w hw f ↦ ?_⟩
  · rw [eval_undo, Prod.snd_inv, Perm.inv_eq_iff_eq, hu]
  · rw [eval_undo, Prod.snd_inv, Perm.inv_eq_iff_eq, hfu w hw]

/-- Every coset of the correction subgroup is dense. -/
theorem dense_class (hl : root m ≠ 1) (hD : Dense (translations m n : Set ℂ))
    (x : ℂ) : Dense {y | parameter m x y ∈ translations m n} := by
  have hn : ((root m)⁻¹ - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (inv_ne_one.mpr hl))
  simp only [parameter, div_eq_mul_inv]
  exact (hD.preimage ((Homeomorph.mulRight₀ _ hn).isOpenMap.comp (isOpenMap_sub_right x)))

private theorem subtract (h : parameter m x y ∈ translations m n)
    (h' : parameter m x z ∈ translations m n) : parameter m y z ∈ translations m n := by
  rw [show parameter m y z = parameter m x z - parameter m x y by unfold parameter; ring]
  exact (translations m n).sub_mem h' h

/-- Connect any two compatible sites without changing any of the forbidden fibres. -/
theorem punctured_matching (hm : 3 ≤ m) (hn : 3 ≤ n) (hl : root m ≠ 1)
    (hD : Dense (translations m n : Set ℂ)) (hp : Patch m n r t q s a) (hq : 0 < q)
    (hF : F.Finite) (hQ : F ⊆ ball 0 q) (hx : x ∈ ball 0 q \ F) (hy : y ∈ ball 0 q \ F)
    (hxy : parameter m x y ∈ translations m n) : Fixing m n r F x y := by
  let P (x y : ℂ) := ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y),
    parameter m p.1 p.2 ∈ translations m n → Fixing m n r F p.1 p.2
  suffices h : P x y from h.self_of_nhds hxy
  refine (punctured hq hF).induction₂ P ?_ ?_ ?_ hx hy
  · intro z hz
    have h := isolate hm hn hl hD hp hq hF hQ hz.1 hz.2
    obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hv)] with y hy'
    exact mem_nhds_prod_iff.mpr ⟨U, hu, V, hy', hsub⟩
  · intro u v w _ _ _ huv hvw
    obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp huv
    obtain ⟨C, hc, D, hd, hcd⟩ := mem_nhds_prod_iff.mp hvw
    refine mem_nhds_prod_iff.mpr ⟨A, ha, D, hd, ?_⟩
    rintro ⟨i, j⟩ ⟨hi, hj⟩ hij
    obtain ⟨k, hk, hkb, hkc⟩ := (dense_class hl hD i).inter_nhds_nonempty (inter_mem hb hc)
    exact (hab (show (i, k) ∈ A ×ˢ B from ⟨hi, hkb⟩) hk).trans
      (hcd (show (k, j) ∈ C ×ˢ D from ⟨hkc, hj⟩) (subtract hk hij))
  · intro u v _ _ huv
    obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp huv
    refine mem_nhds_prod_iff.mpr ⟨B, hb, A, ha, ?_⟩
    rintro ⟨i, j⟩ ⟨hi, hj⟩ hij
    apply Fixing.symm
    apply hab (show (j, i) ∈ A ×ˢ B from ⟨hj, hi⟩)
    change parameter m j i ∈ translations m n
    rw [show parameter m j i = -parameter m i j by unfold parameter; ring]
    exact (translations m n).neg_mem hij

/-- Match arbitrary finite lists in a common patch, with independent displacements
in the correction subgroup and any additional stationary fibres. -/
theorem finite_matching (hm : 3 ≤ m) (hn : 3 ≤ n) (hl : root m ≠ 1)
    (hD : Dense (translations m n : Set ℂ)) (hp : Patch m n r t q s a) (hq : 0 < q)
    {ι : Type*} {I : Set ι} (hI : I.Finite) {X Y : ι → ℂ}
    (hX : Function.Injective X) (hY : Function.Injective Y)
    (hF : F.Finite) (hQ : F ⊆ ball 0 q)
    (h : ∀ i ∈ I, X i ∈ ball 0 q \ F ∧ Y i ∈ ball 0 q \ F ∧
      parameter m (X i) (Y i) ∈ translations m n) :
    ∃ w : Word, (∀ i ∈ I, ∀ v, (eval m n r w).2 (frame (X i) v) = frame (Y i) v) ∧
      ∀ z ∈ F, ∀ v, (eval m n r w).2 (frame z v) = frame z v := by
  induction I, hI using Set.Finite.induction_on generalizing F with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert i I hi hI ih =>
    obtain ⟨hx, hy, hxy⟩ := h i (mem_insert _ _)
    have h' := fun j hj ↦ h j (mem_insert_of_mem i hj : j ∈ insert i I)
    have hfin := (hF.union (hI.image X)).union (hI.image Y)
    obtain ⟨p, hpq, hpF⟩ := (hfin.countable.dense_compl ℝ).inter_open_nonempty _
      isOpen_ball (nonempty_ball.mpr hq : (ball (0 : ℂ) q).Nonempty)
    obtain ⟨z, hxz, hz, hzF⟩ := (dense_class hl hD (X i)).inter_nhds_nonempty
      (inter_mem (isOpen_ball.mem_nhds hpq) (hfin.isClosed.isOpen_compl.mem_nhds hpF))
    simp only [mem_compl_iff, mem_union, not_or] at hzF
    have hXQ : X '' I ⊆ ball 0 q := image_subset_iff.mpr fun j hj ↦ (h' j hj).1.1
    have hYQ : Y '' I ⊆ ball 0 q := image_subset_iff.mpr fun j hj ↦ (h' j hj).2.1.1
    obtain ⟨u, hu, huf⟩ := punctured_matching hm hn hl hD hp hq (hF.union (hI.image X))
      (union_subset hQ hXQ) ⟨hx.1, by simp [hx.2, hX.eq_iff, hi]⟩
      ⟨hz, by simp [hzF]⟩ hxz
    obtain ⟨v, hv, hvf⟩ := punctured_matching hm hn hl hD hp hq (hF.union (hI.image Y))
      (union_subset hQ hYQ) ⟨hz, by simp [hzF]⟩
      ⟨hy.1, by simp [hy.2, hY.eq_iff, hi]⟩ (subtract hxz hxy)
    obtain ⟨w, hw, hwf⟩ := ih (hF.insert z) (insert_subset hz hQ) (by
      intro j hj
      obtain ⟨ha, hb, hc⟩ := h' j hj
      exact ⟨⟨ha.1, not_or.mpr ⟨fun he ↦ hzF.1.2 ⟨j, hj, he⟩, ha.2⟩⟩,
        ⟨hb.1, not_or.mpr ⟨fun he ↦ hzF.2 ⟨j, hj, he⟩, hb.2⟩⟩, hc⟩)
    refine ⟨v ++ w ++ u, ?_, ?_⟩
    · rintro j (rfl | hj) f
      · simp only [eval_append, Prod.snd_mul, Perm.mul_apply, hu, hwf z (mem_insert _ _), hv]
      · simp only [eval_append, Prod.snd_mul, Perm.mul_apply,
          huf _ (.inr (mem_image_of_mem X hj)), hw j hj, hvf _ (.inr (mem_image_of_mem Y hj))]
    · intro b hb f
      simp only [eval_append, Prod.snd_mul, Perm.mul_apply, huf b (.inl hb),
        hwf b (mem_insert_of_mem _ hb), hvf b (.inl hb)]

end TDCSG.Physics.SpinWrap
