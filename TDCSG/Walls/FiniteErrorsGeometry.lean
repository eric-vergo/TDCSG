/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Group

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Finset.Prod

/-!
# Local geometry of finite families of disk permutations

* `exists_isometric_subball`: in every nonempty open ball, each disk permutation agrees
  with a plane isometry on a nonempty open subball.
* `exists_eqOn_or_disjoint_subball`: on one such subball, each pair of permutations in a finite
  family either agrees throughout the subball or maps it to disjoint images.
* `exists_common_syndrome_subball`: for sites in the subball, equality between their errored
  images factors into equality of the sites and equality of the errors at the subball's centre.
-/

@[expose] public section

open Equiv Metric Set

namespace TDCSG.FiniteErrors

private def LocallyIsometric (f : ℂ → ℂ) : Prop :=
  ∀ (p : ℂ) (ε : ℝ), 0 < ε →
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
      ∃ F : ℂ ≃ᵢ ℂ, EqOn f F (ball q δ)

private theorem LocallyIsometric.comp {f g : ℂ → ℂ} (hf : LocallyIsometric f)
    (hg : LocallyIsometric g) : LocallyIsometric (f ∘ g) := by
  intro p ε hε
  obtain ⟨q, δ, hδ, hsub, G, hG⟩ := hg p ε hε
  obtain ⟨w, s, hs, hw, F, hF⟩ := hf (G q) δ hδ
  have hpre : ball (G.symm w) s = G ⁻¹' ball w s := (G.preimage_ball _ _).symm
  have hsub' : ball (G.symm w) s ⊆ ball q δ := by
    rw [hpre, ← G.isometry.preimage_ball q δ]
    exact preimage_mono hw
  refine ⟨G.symm w, s, hs, hsub'.trans hsub, G.trans F, fun z hz ↦ ?_⟩
  have hz' : G z ∈ ball w s := by rwa [hpre] at hz
  change f (g z) = F (G z)
  rw [hG (hsub' hz), hF hz']

private theorem locallyIsometric_diskPerm (n : ℕ) (c : ℂ) (r : ℝ) :
    LocallyIsometric (diskPerm n c r) ∧ LocallyIsometric (⇑((diskPerm n c r)⁻¹)) := by
  let ρ := rotationIsometry n c
  have hsubball (p : ℂ) (ε : ℝ) (hε : 0 < ε) :
      ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
        (ball q δ ⊆ ball c r ∨ ball q δ ⊆ (closedBall c r)ᶜ) := by
    have h : ¬ ball p ε ⊆ sphere c r := by
      intro h
      have he := interior_maximal h isOpen_ball
      rw [interior_sphere'] at he
      exact he (mem_ball_self hε)
    obtain ⟨q, hq, hqc⟩ := not_subset.mp h
    rcases lt_or_gt_of_ne (show dist q c ≠ r from hqc) with hlt | hgt
    · obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) q
        ⟨hq, mem_ball.mpr hlt⟩
      exact ⟨q, δ, hδ, hs.trans inter_subset_left, Or.inl (hs.trans inter_subset_right)⟩
    · obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp
        (isOpen_ball.inter isClosed_closedBall.isOpen_compl) q
        ⟨hq, fun hqc' ↦ hgt.not_ge (mem_closedBall.mp hqc')⟩
      exact ⟨q, δ, hδ, hs.trans inter_subset_left, Or.inr (hs.trans inter_subset_right)⟩
  constructor
  · intro p ε hε
    obtain ⟨q, δ, hδ, hsub, hin | hout⟩ := hsubball p ε hε
    · exact ⟨q, δ, hδ, hsub, ρ,
        fun _ hz ↦ diskRotation_of_mem (ball_subset_closedBall (hin hz))⟩
    · exact ⟨q, δ, hδ, hsub, IsometryEquiv.refl ℂ,
        fun _ hz ↦ diskRotation_of_notMem (hout hz)⟩
  · intro p ε hε
    obtain ⟨q, δ, hδ, hsub, hin | hout⟩ := hsubball p ε hε
    · refine ⟨q, δ, hδ, hsub, ρ.symm, fun z hz ↦ ?_⟩
      have hc : ρ c = c := rotationIsometry_self n c
      have hd : dist (ρ.symm z) c = dist z c := by
        simpa only [ρ.apply_symm_apply, hc] using (ρ.isometry.dist_eq (ρ.symm z) c).symm
      have hmem : ρ.symm z ∈ closedBall c r := by
        rw [mem_closedBall, hd]
        exact (mem_ball.mp (hin hz)).le
      rw [Perm.inv_eq_iff_eq, diskPerm_apply, diskRotation_of_mem hmem]
      exact (ρ.apply_symm_apply z).symm
    · refine ⟨q, δ, hδ, hsub, IsometryEquiv.refl ℂ, fun z hz ↦ ?_⟩
      change ((diskPerm n c r)⁻¹) z = z
      rw [Perm.inv_eq_iff_eq, diskPerm_apply, diskRotation_of_notMem (hout hz)]

/-- Each disk permutation agrees with a plane isometry on a nonempty subball of any open ball. -/
theorem exists_isometric_subball {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} (g : GG n₁ n₂ r₁ r₂)
    {p : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
      ∃ F : ℂ ≃ᵢ ℂ, EqOn g.val F (ball q δ) := by
  suffices ∀ g ∈ GG n₁ n₂ r₁ r₂, LocallyIsometric g ∧ LocallyIsometric (⇑(g⁻¹)) from
    (this g.val g.property).1 p ε hε
  rw [GG_eq_closure]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact locallyIsometric_diskPerm n₁ leftCenter r₁
    · exact locallyIsometric_diskPerm n₂ rightCenter r₂
  | one =>
    have h : LocallyIsometric (1 : Perm ℂ) := fun p ε hε ↦
      ⟨p, ε, hε, Subset.rfl, IsometryEquiv.refl ℂ, fun _ _ ↦ rfl⟩
    exact ⟨h, by simpa only [inv_one] using h⟩
  | mul g h _ _ hg hh =>
    exact ⟨hg.1.comp hh.1, by rw [mul_inv_rev]; exact hh.2.comp hg.2⟩
  | inv g _ hg => exact ⟨hg.2, by simpa only [inv_inv] using hg.1⟩

private theorem exists_pair_subball {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} (g h : GG n₁ n₂ r₁ r₂)
    {p : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
      (EqOn g.val h.val (ball q δ) ∨ Disjoint (g.val '' ball q δ) (h.val '' ball q δ)) := by
  classical
  obtain ⟨q, δ, hδ, hsub, G, hg⟩ := exists_isometric_subball g hε
  obtain ⟨w, s, hs, hw, H, hh⟩ := exists_isometric_subball h hδ
  by_cases he : EqOn g.val h.val (ball w s)
  · exact ⟨w, s, hs, hw.trans hsub, Or.inl he⟩
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ ball w s, g.val z ≠ h.val z := by
    unfold EqOn at he
    push Not at he
    exact he
  obtain ⟨t, ht, hzs⟩ := exists_ball_subset_ball hz
  let d := min t (dist (G z) (H z) / 2)
  have hd : 0 < d := lt_min ht (half_pos (dist_pos.mpr (by rwa [← hg (hw hz), ← hh hz])))
  have hds : ball z d ⊆ ball w s := (ball_subset_ball (min_le_left ..)).trans hzs
  refine ⟨z, d, hd, hds.trans (hw.trans hsub), Or.inr ?_⟩
  rw [(hg.mono (hds.trans hw)).image_eq, (hh.mono hds).image_eq, G.image_ball, H.image_ball]
  exact ball_disjoint_ball (by linarith [min_le_right t (dist (G z) (H z) / 2)])

private theorem exists_subball_forall_finset {α : Type*} (s : Finset α) (P : α → Set ℂ → Prop)
    (hP : ∀ a, ∀ (p : ℂ) (ε : ℝ), 0 < ε →
      ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧ P a (ball q δ))
    (hmono : ∀ a, ∀ {U V : Set ℂ}, U ⊆ V → P a V → P a U)
    {p : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧ ∀ a ∈ s, P a (ball q δ) := by
  classical
  induction s using Finset.induction_on generalizing p ε with
  | empty => exact ⟨p, ε, hε, Subset.rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨q, δ, hδ, hsub, h⟩ := ih hε
    obtain ⟨w, t, ht, hw, ha⟩ := hP a q δ hδ
    refine ⟨w, t, ht, hw.trans hsub, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · exact hmono b hw (h b hb)

/-- On one subball every pair of errors agrees everywhere or has disjoint images. -/
theorem exists_eqOn_or_disjoint_subball {n₁ n₂ : ℕ} {r₁ r₂ : ℝ}
    (E : Finset (GG n₁ n₂ r₁ r₂)) {p : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
      ∀ g ∈ E, ∀ h ∈ E,
        EqOn g.val h.val (ball q δ) ∨ Disjoint (g.val '' ball q δ) (h.val '' ball q δ) := by
  obtain ⟨q, δ, hδ, hsub, he⟩ := exists_subball_forall_finset (E ×ˢ E)
    (fun gh U ↦ EqOn gh.1.val gh.2.val U ∨ Disjoint (gh.1.val '' U) (gh.2.val '' U))
    (fun gh _ _ hε ↦ exists_pair_subball gh.1 gh.2 hε)
    (fun _ _ _ hsub h ↦ h.imp (fun he ↦ he.mono hsub)
      (fun hd ↦ hd.mono (image_mono hsub) (image_mono hsub))) hε
  exact ⟨q, δ, hδ, hsub, fun g hg h hh ↦ he (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩)⟩

/-- Every site in the subball has the same error syndrome as its centre. -/
theorem exists_common_syndrome_subball {n₁ n₂ : ℕ} {r₁ r₂ : ℝ}
    (E : Finset (GG n₁ n₂ r₁ r₂)) {p : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
      ∀ g ∈ E, ∀ h ∈ E, ∀ x ∈ ball q δ, ∀ y ∈ ball q δ,
        (g.val x = h.val y ↔ x = y ∧ g.val q = h.val q) := by
  obtain ⟨q, δ, hδ, hsub, he⟩ := exists_eqOn_or_disjoint_subball E hε
  refine ⟨q, δ, hδ, hsub, fun g hg h hh x hx y hy ↦ ?_⟩
  rcases he g hg h hh with he | hd
  · simp only [he hx, h.val.injective.eq_iff, he (mem_ball_self hδ), and_true]
  · have hn {u v : ℂ} (hu : u ∈ ball q δ) (hv : v ∈ ball q δ) : g.val u ≠ h.val v := by
      intro h
      exact disjoint_left.mp hd (mem_image_of_mem _ hu) ⟨v, hv, h.symm⟩
    simp [hn hx hy, hn (mem_ball_self hδ) (mem_ball_self hδ)]

end TDCSG.FiniteErrors

end
