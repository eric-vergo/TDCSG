/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ThinWallLift
public import TDCSG.Walls.ThinWallDual
public import TDCSG.Walls.PrefixSafe
public import TDCSG.CriticalRadius.LineDichotomy
import all TDCSG.CriticalRadius.LineDichotomy
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Closed unions of lines cutting every component of a fivefold orbit -/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius TDCSG.Five
open scoped goldenRatio

namespace TDCSG.ThinWall

/-- These walls are an exact countable union of lines in five directions. -/
theorem walls_lines {B : Set ℝ} (hk : B.Countable) :
    ∃ L : Set (ℂ × ℂ), L.Countable ∧ walls B = ⋃ l ∈ L, realAffineLine l := by
  let u (j : Fin 5) := zeta ^ j.val
  have hu (j) : u j ≠ 0 := pow_ne_zero _ (isPrimitiveRoot_zeta.ne_zero (by decide))
  let f (j : Fin 5) (t : ℝ) := (↑(t / 2) / u j, Complex.I / u j)
  refine ⟨⋃ j, f j '' B, countable_iUnion fun j ↦ hk.image _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine mem_iUnion₂.mpr ⟨f j (proj j x), mem_iUnion.mpr ⟨j, _, hj, rfl⟩,
      (u j * x).im, ?_⟩
    change ↑(2 * (u j * x).re / 2) / u j + _ * (Complex.I / u j) = x
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← mul_div_assoc,
      ← add_div, Complex.re_add_im, mul_div_cancel_left₀ _ (hu j)]
  · intro hx
    obtain ⟨l, hl, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hl
    obtain ⟨s, rfl⟩ := hx
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change 2 * (u j * (↑(t / 2) / u j + ↑s * (Complex.I / u j))).re ∈ B
    rw [← mul_div_assoc, ← add_div, mul_div_cancel₀ _ (hu j)]
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using ht

theorem walls_closed {B : Set ℝ} (hc : IsClosed B) : IsClosed (walls B) :=
  isClosed_iUnion_of_finite fun _ ↦ hc.preimage (by unfold proj; fun_prop)

theorem walls_nowhereDense {B : Set ℝ} (hc : IsClosed B) (hk : B.Countable) :
    IsNowhereDense (walls B) := by
  rw [(walls_closed hc).isNowhereDense_iff]
  obtain ⟨L, hL, he⟩ := walls_lines hk
  have hm : IsMeagre (walls B) := by
    rw [he]
    exact isMeagre_biUnion hL fun l _ ↦
      ((isClosed_realAffineLine l).isNowhereDense_iff.mpr (interior_realAffineLine l)).isMeagre
  exact eq_empty_iff_forall_notMem.mpr fun x hx ↦
    not_isMeagre_of_isOpen isOpen_interior ⟨x, hx⟩ (hm.mono interior_subset)

private lemma traps_many {F T : Set ℝ} (hF : F.Finite) (hT : T.Countable) :
    ∃ B : Set ℝ, IsClosed B ∧ B.Countable ∧ Disjoint B F ∧ ∀ t ∈ T, Traps B t := by
  classical
  let S : Finset ℝ := {1, -1, φ - 1, -(φ - 1)}
  have hs {s : ℝ} (h : s ∈ S) : s ≠ 0 := by
    have hφ : φ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt Real.one_lt_goldenRatio)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with hh | hh | hh | hh <;> rw [hh]
    exacts [one_ne_zero, neg_ne_zero.mpr one_ne_zero, hφ, neg_ne_zero.mpr hφ]
  obtain ⟨K, hc, hk, hd, hn⟩ := exists_barrier
    (S.finite_toSet.image2 (· * ·) hF) (S.countable_toSet.image2 hT (· * ·))
  let B := ⋃ s ∈ S, (s * ·) ⁻¹' K
  refine ⟨B, isClosed_biUnion_finset fun _ _ ↦ hc.preimage (by fun_prop),
    S.countable_toSet.biUnion fun _ h ↦ hk.preimage (fun _ _ e ↦ mul_left_cancel₀ (hs h) e),
    disjoint_left.mpr ?_, fun t ht p ↦ ?_⟩
  · intro t ht h
    obtain ⟨s, hS, he⟩ := mem_iUnion₂.mp ht
    exact disjoint_left.mp hd he ⟨s, hS, t, h, rfl⟩
  · have aux (s : ℝ) (h : s ∈ S) (M : ℤ) :
        ∃ N : ℤ, M < N ∧ ∀ z : ℝ, t + z ∉ B → ∀ u v : ℤ,
          s * z = u + v * φ → v ≤ N + 4 → v < N := by
      obtain ⟨N, hN, he⟩ := hn (s * t) ⟨s, h, t, ht, rfl⟩ M
      refine ⟨N, hN, fun z hz u v e hv ↦ lt_of_not_ge fun hv' ↦ ?_⟩
      apply hz
      exact mem_iUnion₂.mpr ⟨s, h, by rw [mem_preimage, mul_add, e]; exact he u v hv' hv⟩
    obtain ⟨A, hA, ha⟩ := aux (φ - 1) (by simp [S]) p.1
    obtain ⟨C, hC, hc⟩ := aux (-(φ - 1)) (by simp [S]) (-p.1)
    obtain ⟨U, hU, hu⟩ := aux 1 (by simp [S]) p.2
    obtain ⟨V, hV, hv⟩ := aux (-1) (by simp [S]) (-p.2)
    refine ⟨_, (finite_Ioo (-C) A).prod (finite_Ioo (-V) U),
      ⟨⟨by omega, hA⟩, by omega, hU⟩, ?_⟩
    rintro a ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩ b h₁ h₂ hz
    rw [abs_le] at h₁ h₂
    refine ⟨⟨neg_lt.mpr (hc _ hz (b.1 - b.2) (-b.1) ?_ (by omega)),
      ha _ hz (b.2 - b.1) b.1 ?_ (by omega)⟩,
      neg_lt.mpr (hv _ hz (-b.1) (-b.2) ?_ (by omega)),
      hu _ hz b.1 b.2 (one_mul _) (by omega)⟩
    · push_cast
      linear_combination -b.2 * Real.goldenRatio_sq
    · push_cast
      linear_combination b.2 * Real.goldenRatio_sq
    · push_cast
      ring

/-- Simultaneous fragmentation for any countable family of seeds. Each anchor has
one finite set of possible safe endpoints over all radii. The wall can be required
to miss any prescribed finite set, for example all vertices of selected paths. -/
theorem exists_common_wall {S F : Set ℂ} (hS : S.Countable) (hF : F.Finite) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ Disjoint D F ∧
      (∃ L : Set (ℂ × ℂ), L.Countable ∧ D = ⋃ l ∈ L, realAffineLine l) ∧
      ∀ x ∈ S, ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s x, (⋃ r : ℝ, component 5 r D a).Finite := by
  obtain ⟨B, hc, hk, hd, hb⟩ := traps_many
    (finite_iUnion fun j ↦ hF.image (proj j)) (countable_iUnion fun j ↦ hS.image (proj j))
  refine ⟨walls B, walls_closed hc, walls_nowhereDense hc hk, disjoint_left.mpr ?_,
    walls_lines hk, fun x hx _ _ ha ↦
      finite_components (fun j ↦ hb _ (mem_iUnion.mpr ⟨j, x, hx, rfl⟩)) ha⟩
  intro t ht h
  obtain ⟨j, hj⟩ := mem_iUnion.mp ht
  exact disjoint_left.mp hd hj (mem_iUnion.mpr ⟨j, _, h, rfl⟩)

/-- A wall missing any prescribed finite set cuts each anchor's endpoints down to
a finite set even when taking the union over all radii. -/
theorem exists_protected_wall (x : ℂ) {F : Set ℂ} (hF : F.Finite) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ Disjoint D F ∧
      (∃ L : Set (ℂ × ℂ), L.Countable ∧ D = ⋃ l ∈ L, realAffineLine l) ∧
      ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s x, (⋃ r : ℝ, component 5 r D a).Finite := by
  obtain ⟨D, hc, hn, hd, hl, hf⟩ := exists_common_wall (countable_singleton x) hF
  exact ⟨D, hc, hn, hd, hl, hf x rfl⟩

/-- One closed nowhere dense censor works for all radii and all anchors of this seed. -/
theorem exists_wall (x : ℂ) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧
      (∃ L : Set (ℂ × ℂ), L.Countable ∧ D ⊆ ⋃ l ∈ L, realAffineLine l) ∧
      ∀ r : ℝ, ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite := by
  obtain ⟨D, hc, hn, -, ⟨L, hL, he⟩, hf⟩ := exists_protected_wall x (finite_singleton x)
  exact ⟨D, hc, hn, ⟨L, hL, he.subset⟩, fun r a ha ↦
    (hf r a ha).subset (subset_iUnion (fun t ↦ component 5 t D a) r)⟩

/-- Intersecting the wall with the reachable sites gives a countable censor,
without any promise of closedness. -/
theorem exists_countable_wall {S F : Set ℂ} (hS : S.Countable) (hF : F.Finite) :
    ∃ D : Set ℂ, D.Countable ∧ IsNowhereDense D ∧ Disjoint D F ∧
      ∀ x ∈ S, ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s x, (⋃ r : ℝ, component 5 r D a).Finite := by
  obtain ⟨D, -, hn, hd, -, hf⟩ := exists_common_wall hS hF
  refine ⟨D ∩ _, (countable_saturation hS).mono inter_subset_right, hn.mono inter_subset_left,
    hd.mono_left inter_subset_left, fun x hx s a ha ↦ (hf x hx s a ha).subset ?_⟩
  apply iUnion_mono
  rintro r _ ⟨w, hw, rfl⟩
  refine ⟨w, fun u hu he ↦ hw u hu ⟨he, mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr
    ⟨max s r, ?_⟩⟩⟩, rfl⟩
  have he' := orbit_mono 5 5 (le_max_left s r) (le_max_left s r) x ha
  rw [← orbit_eq_of_mem he']
  exact orbit_mono 5 5 (le_max_right s r) (le_max_right s r) a
    (applyWord_mem_orbit _ (mem_orbit_self ..))

open Metric TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

/-- A finite supply of sites excludes every sufficiently wide bank. -/
theorem bank_cutoff {S : Set ℂ} (hS : S.Finite) :
    ∃ m : ℕ, ∀ k ≥ m, ¬ Bank S k := by
  refine ⟨2 * (S.ncard + 2), fun k hk hb ↦ ?_⟩
  have he := (hb.fits (by omega) hk).sites (by omega)
  rw [← hS.cast_ncard_eq, ENat.natCast_le_natCast] at he
  omega

/-- The same orbit supports arbitrary bank widths with a fresh surviving anchor,
while every individual anchor has a finite supply even over all radii. -/
theorem bank_separation (x : ℂ) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ x ∉ D ∧
      (∃ L : Set (ℂ × ℂ), L.Countable ∧ D = ⋃ l ∈ L, realAffineLine l) ∧
      ∀ r : ℝ, criticalRadius 5 < r → (orbit 5 5 r r x).Infinite →
        (∀ ρ : ℝ, 0 < ρ → ∀ m : ℕ, 0 < m → ∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ,
          a ∉ D ∧ Bank (component 5 r D a ∩ ball 0 ρ) m) ∧
        ∀ a ∈ orbit 5 5 r r x, (⋃ s : ℝ, component 5 s D a).Finite ∧
          ∃ m : ℕ, ∀ k ≥ m, ¬ Bank (⋃ s : ℝ, component 5 s D a) k := by
  obtain ⟨D, hc, hn, hd, hl, hf⟩ := exists_protected_wall x (finite_singleton x)
  exact ⟨D, hc, hn, disjoint_singleton_right.mp hd, hl, fun r hr hi ↦
    ⟨fun _ hρ _ hm ↦ bank_any hr hρ hm hi hn, fun a ha ↦
      ⟨hf r a ha, bank_cutoff (hf r a ha)⟩⟩⟩

end TDCSG.ThinWall
