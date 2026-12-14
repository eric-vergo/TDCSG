/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenCorrelation
import all TDCSG.Walls.StarCodeLens

/-!
# Indistinguishable sites in the golden zoom

Take the five affine endpoint classes with a compact internal window. Even giving the
observer the true affine class, no fixed radius of exact relative positions selects an
embedded four-window model. Sites of weights two and zero give opposite answers inside
a common open set of internal coordinates. The source may break boundary ties arbitrarily.
-/

@[expose] public section

open Set Metric Filter
open scoped goldenRatio

namespace TDCSG.Five.GoldenLocal

open Label GoldenPair GoldenCorrelation

/-- An oriented patch expressed in coordinates relative to its centre. -/
def patch (X : Set ℂ) (s : ℝ) (x : ℂ) : Set ℂ := {v | ‖v‖ ≤ s ∧ x + v ∈ X}

/-- A similarity with origin in class `i` and multiplier twice the projection of `d`. -/
noncomputable def place (i : Fin 5) (a d : Label) (z : ℂ) : ℂ :=
  proj (endpointLabel i a) + 2 * proj d * z

private theorem refine_open {S : Set Label} (hS : S.Finite) {W U : Set ℂ}
    (hW : IsClosed W) (hU : IsOpen U) (hne : U.Nonempty) {f : ℂ → ℂ} (hf : Continuous f)
    (hfo : IsOpenMap f) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ b ∈ S, ∀ z ∈ V, ∀ w ∈ V,
        f z + internal b ∈ W → f w + internal b ∈ interior W := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨U, hU, hne, Subset.rfl, by simp⟩
  | @insert b S _ _ ih =>
    obtain ⟨V, ho, hn, hs, h⟩ := ih
    let g (z : ℂ) := f z + internal b
    have hg : Continuous g := hf.add continuous_const
    by_cases ht : V ⊆ g ⁻¹' W
    · have hi : V ⊆ g ⁻¹' interior W := by
        have he : IsOpenMap g := (isOpenMap_add_right _).comp hfo
        exact fun z hz ↦ interior_maximal (image_subset_iff.mpr ht) (he V ho)
          (mem_image_of_mem g hz)
      refine ⟨V, ho, hn, hs, ?_⟩
      rintro c (rfl | hc) z hz w hw
      · exact fun _ ↦ hi hw
      · exact h c hc z hz w hw
    · obtain ⟨z, hz, hz'⟩ := not_subset.mp ht
      refine ⟨V ∩ (g ⁻¹' W)ᶜ, ho.inter (hW.preimage hg).isOpen_compl, ⟨z, hz, hz'⟩,
        inter_subset_left.trans hs, ?_⟩
      rintro c (rfl | hc) u hu v hv
      · exact fun he ↦ (hu.2 he).elim
      · exact h c hc u hu.1 v hv.1

variable {X W : Set ℂ} {i : Fin 5} {a d : Label}

private theorem weight_endpoint (i : Fin 5) {b : Label} (hb : weight b = 0) :
    weight (endpointLabel i b) = 0 := by simp [endpointLabel, hb]

private theorem star_mem (hX : X ⊆ endpointWindow W) {b : Label} (hb : proj b ∈ X) :
    internal b ∈ W := by
  obtain ⟨j, c, _, he, hi⟩ := hX hb
  have h := (internal_eq_zero_iff_proj_eq_zero (endpointLabel j c - b)).mpr
    (by rw [map_sub, he, sub_self])
  rw [internal_sub, sub_eq_zero] at h
  exact h ▸ hi

/-- A common open cell of internal coordinates works simultaneously on every weight
layer of an affine copy of the cyclotomic ring. -/
theorem same_patch_on_open {U : Set ℂ} (hW : IsCompact W)
    (hmin : endpointWindow (interior W) ⊆ X) (hmax : X ⊆ endpointWindow W)
    (i : Fin 5) (ha : weight a = 0) (hd : weight d = 0) (hne : proj d ≠ 0)
    (hU : IsOpen U) (hu : U.Nonempty)
    (hadmit : ∀ t : Label, weight t = 2 → internal t ∈ U → place i a d (proj t) ∈ X)
    (s : ℝ) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ t : Label, internal t ∈ V → place i a d (proj t) ∈ X) ∧
      ∀ t u : Label, internal t ∈ V → internal u ∈ V →
        patch X s (place i a d (proj t)) = patch X s (place i a d (proj u)) := by
  obtain ⟨H, hH⟩ := (isBounded_iff_subset_closedBall 0).mp hW.isBounded
  let f (z : ℂ) := internal (endpointLabel i a) + 2 * internal d * z
  have hi : 2 * internal d ≠ 0 :=
    mul_ne_zero (by norm_num) (mt (internal_eq_zero_iff_proj_eq_zero d).mp hne)
  have hf : IsOpenMap f :=
    (isOpenMap_add_left _).comp (Homeomorph.mulLeft₀ _ hi).isOpenMap
  obtain ⟨V, hVo, hVn, hVu, hV⟩ := refine_open (finite_window 0 (max s 0) (2 * H))
    hW.isClosed hU hu (by unfold f; fun_prop : Continuous f) hf
  let c (t : Label) := a + convolution d t
  let b (t : Label) := endpointLabel i (c t)
  have hc (t) : weight (c t) = 0 := by simp [c, ha, hd, weight_convolution]
  have hp (t) : proj (b t) = place i a d (proj t) := by
    simp only [b, c, place, endpointLabel, map_add, proj_convolution]
    ring
  have hs (t) : internal (b t) = f (internal t) := by
    simp only [b, c, f, endpointLabel, internal_add, internal_convolution]
    ring
  have move (t u : Label) (ht : internal t ∈ V) (hu : internal u ∈ V)
      (hx : place i a d (proj t) ∈ X) (v : ℂ) (hv : ‖v‖ ≤ max s 0)
      (hy : place i a d (proj t) + v ∈ X) : place i a d (proj u) + v ∈ X := by
    rw [← hp] at hx hy ⊢
    obtain ⟨j, m, hm, he, hw⟩ := hmax hy
    let e := endpointLabel j m - b t
    have pe : proj e = v := by simp [e, he]
    have we : weight e = 0 := by
      rw [show e = _ from rfl, map_sub, weight_endpoint j hm, weight_endpoint i (hc t), sub_zero]
    have ie : ‖internal e‖ ≤ 2 * H := by
      rw [show e = _ from rfl, internal_sub]
      apply (norm_sub_le ..).trans
      linarith [mem_closedBall_zero_iff.mp (hH hw),
        mem_closedBall_zero_iff.mp (hH (star_mem hmax hx))]
    have hw' := hV e ⟨we, pe ▸ hv, ie⟩ _ ht _ hu
    rw [← hs, ← hs] at hw'
    have he' : b t + e = endpointLabel j m := add_sub_cancel ..
    have he'' : endpointLabel j (m + c u - c t) = b u + e := by
      unfold e b endpointLabel
      abel
    refine hmin ⟨j, m + c u - c t, by simp [hm, hc], ?_, ?_⟩
    · rw [he'', map_add, pe]
    · rw [he'', internal_add]
      exact hw' (by rw [← internal_add, he']; exact hw)
  obtain ⟨_, ⟨t, ht, rfl⟩, htv⟩ := (dense_internal_weight 2).exists_mem_open hVo hVn
  have all_mem (u) (hu : internal u ∈ V) : place i a d (proj u) ∈ X := by
    have h := hadmit t ht (hVu htv)
    simpa using move t u htv hu h 0 (by simp) (by simpa)
  refine ⟨V, hVo, hVn, hVu, all_mem, fun u v hu hv ↦ ?_⟩
  ext z
  exact ⟨fun h ↦ ⟨h.1, move u v hu hv (all_mem u hu) z (h.1.trans (le_max_left ..)) h.2⟩,
    fun h ↦ ⟨h.1, move v u hv hu (all_mem v hv) z (h.1.trans (le_max_left ..)) h.2⟩⟩

private theorem collision {U Y : Set ℂ} (hW : IsCompact W)
    (hmin : endpointWindow (interior W) ⊆ X) (hmax : X ⊆ endpointWindow W)
    (ha : weight a = 0) (hd : weight d = 0) (hne : proj d ≠ 0)
    (ho : IsOpen U) (hu : U.Nonempty)
    (h₂ : ∀ t : Label, weight t = 2 → internal t ∈ U → proj t ∈ Y)
    (h₀ : ∀ t : Label, weight t = 0 → proj t ∉ Y)
    (he : place i a d '' Y ⊆ X) (s : ℝ) :
    ∃ x ∈ place i a d '' Y, ∃ y ∈ X \ (place i a d '' Y), patch X s x = patch X s y := by
  obtain ⟨V, hv, hn, hs, hm, hp⟩ := same_patch_on_open hW hmin hmax i ha hd hne ho hu
    (fun t ht hx ↦ he (mem_image_of_mem _ (h₂ t ht hx))) s
  obtain ⟨_, ⟨t, ht, rfl⟩, htv⟩ := (dense_internal_weight 2).exists_mem_open hv hn
  obtain ⟨_, ⟨u, hwu, rfl⟩, huv⟩ := (dense_internal_weight 0).exists_mem_open hv hn
  refine ⟨_, mem_image_of_mem _ (h₂ t ht (hs htv)), _, ⟨hm u huv, ?_⟩, hp t u htv huv⟩
  rintro ⟨z, hz, heq⟩
  have eq : z = proj u := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hne)
    (add_left_cancel heq)
  exact h₀ u hwu (eq ▸ hz)

private theorem weight_zero_absent (u : ℂ) (t : Label) (h : weight t = 0) :
    proj t ∉ penroseWindow u := by
  rintro ⟨b, hb, hwin⟩
  have he := weight_congr hb
  rcases hwin with ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ <;> omega

/-- Every embedded closed four-window model has a member and a nonmember with
exactly the same oriented patch, for arbitrary translation of the internal test. -/
theorem window_collision (hW : IsCompact W)
    (hmin : endpointWindow (interior W) ⊆ X) (hmax : X ⊆ endpointWindow W)
    (ha : weight a = 0) (hd : weight d = 0) (hne : proj d ≠ 0)
    (u : ℂ) (he : place i a d '' penroseWindow u ⊆ X) (s : ℝ) :
    let Y := place i a d '' penroseWindow u
    ∃ x ∈ Y, ∃ y ∈ X \ Y, patch X s x = patch X s y := by
  refine collision hW hmin hmax ha hd hne (isOpen_ball (x := -u) (ε := 5 / 4))
    ⟨-u, mem_ball_self (by norm_num)⟩ ?_ (weight_zero_absent u) he s
  intro t ht hx
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx
  exact ⟨t, rfl, .inr (.inl ⟨ht, mem_scaled_pentagon_of_small
    (by rw [norm_neg, Complex.norm_of_nonneg Real.goldenRatio_pos.le]) hx⟩)⟩

/-- The obstruction persists on either one-sided Penrose limit, including
arbitrary choices at the source window boundary. -/
theorem side_collision (hW : IsCompact W)
    (hmin : endpointWindow (interior W) ⊆ X) (hmax : X ⊆ endpointWindow W)
    (ha : weight a = 0) (hd : weight d = 0) (hne : proj d ≠ 0)
    (k : ℕ) (he : place i a d '' penroseSide k ⊆ X) (s : ℝ) :
    let Y := place i a d '' penroseSide k
    ∃ x ∈ Y, ∃ y ∈ X \ Y, patch X s x = patch X s y := by
  refine collision hW hmin hmax ha hd hne (isOpen_ball (x := (0 : ℂ)) (ε := 5 / 4))
    ⟨0, mem_ball_self (by norm_num)⟩ ?_ ?_ he s
  · exact fun _ ht hx ↦ mem_penroseSide_of_middle k (.inl ht) (mem_ball_zero_iff.mp hx)
  · intro t ht hx
    simp only [penroseSide, mem_ofPred_eq] at hx
    obtain ⟨_, hu⟩ := Eventually.exists hx
    exact weight_zero_absent _ t ht hu

end TDCSG.Five.GoldenLocal
