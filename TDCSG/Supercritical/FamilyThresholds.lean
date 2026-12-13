/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Family
public import TDCSG.Supercritical.Thresholds

/-!
# Physical and spin parameters at the orbit thresholds

Physical threshold radii scale with half the distance between the centres.
Each normalized threshold is the infimum of the positive radii for which the
corresponding universal orbit property holds on a fixed pair of spin directions.
-/

public section

open Set TDCSG.Family

namespace TDCSG.Supercritical

variable {a b : ℂ} {m n : ℕ} {R : ℝ}
  {P Q : ℝ → Set ℂ → Prop} {D E : ℝ → Set ℂ}

/-- A change of length unit transports the entire set of positive radii. -/
theorem positiveRadii_scale (hab : a ≠ b)
    (h : ∀ R > 0, P R (D R) ↔ Q (2 * R / dist a b) (E (2 * R / dist a b))) :
    positiveRadii P D = (fun r ↦ dist a b / 2 * r) '' positiveRadii Q E := by
  have hd := dist_pos.mpr hab
  ext R
  constructor
  · rintro ⟨hR, hp⟩
    exact ⟨2 * R / dist a b, ⟨by positivity, (h R hR).mp hp⟩, by field_simp⟩
  · rintro ⟨r, ⟨hr, hq⟩, rfl⟩
    refine ⟨by positivity, (h _ (by positivity)).mpr ?_⟩
    rwa [show 2 * (dist a b / 2 * r) / dist a b = r by field_simp]

/-- Threshold scaling also holds for an empty radius set, with the real infimum convention. -/
theorem sInf_positiveRadii_scale (hab : a ≠ b)
    (h : ∀ R > 0, P R (D R) ↔ Q (2 * R / dist a b) (E (2 * R / dist a b))) :
    sInf (positiveRadii P D) = dist a b / 2 * sInf (positiveRadii Q E) := by
  rw [positiveRadii_scale hab h]
  rcases (positiveRadii Q E).eq_empty_or_nonempty with he | hn
  · simp [he, Real.sInf_empty]
  · have hd := dist_pos.mpr hab
    exact ((OrderIso.mulLeft₀ (dist a b / 2) (by positivity)).map_csInf' hn
      bddBelow_positiveRadii).symm

theorem firstRadiusAt_eq (hab : a ≠ b) (m n : ℕ) :
    sInf (positiveRadii (HasInfiniteAt m n a b) (closedUnionAt a b)) =
      dist a b / 2 * firstRadius m n := by
  unfold firstRadius
  apply sInf_positiveRadii_scale hab
  intro R _
  rw [hasInfiniteAt_iff hab, image_closedUnionAt]

theorem superRadiusAt_eq (hab : a ≠ b) (m n : ℕ) :
    sInf (positiveRadii (AllInfiniteAt m n a b) (closedUnionAt a b)) =
      dist a b / 2 * superRadius m n := by
  unfold superRadius
  apply sInf_positiveRadii_scale hab
  intro R _
  rw [allInfiniteAt_iff hab, image_closedUnionAt]

theorem denseRadiusAt_eq (hab : a ≠ b) (m n : ℕ) :
    sInf (positiveRadii (HasDenseAt m n a b) (closedUnionAt a b)) =
      dist a b / 2 * denseRadius m n := by
  unfold denseRadius
  apply sInf_positiveRadii_scale hab
  intro R _
  rw [hasDenseAt_iff hab, image_closedUnionAt]

theorem minimalRadiusAt_eq (hab : a ≠ b) (m n : ℕ) :
    sInf (positiveRadii (AllDenseAt m n a b) (closedUnionAt a b)) =
      dist a b / 2 * minimalRadius m n := by
  unfold minimalRadius
  apply sInf_positiveRadii_scale hab
  intro R _
  rw [allDenseAt_iff hab, image_closedUnionAt]

/-- The physical threshold for universal infinitude is attained. -/
theorem allInfiniteAt_closedUnion_iff (hab : a ≠ b) (h : Admissible m n) :
    AllInfiniteAt m n a b R (closedUnionAt a b R) ↔ dist a b / 2 * superRadius m n ≤ R := by
  rw [allInfiniteAt_iff hab, image_closedUnionAt, allInfinite_closedUnion_iff h,
    le_div_iff₀ (dist_pos.mpr hab)]
  constructor <;> intro hR <;> linarith

/-- Positive radii along the two fixed finite-order spin directions. -/
def spinRadii (m n : ℕ) (S : Set SpinPair) : Set ℝ :=
  {r | 0 < r ∧ (encode m r, encode n r) ∈ S}

theorem spinRadii_hasInfinite (m n : ℕ) :
    spinRadii m n spinHasInfinite = positiveRadii (HasInfinite m n) closedUnion := by
  ext r
  exact and_congr_right fun hr ↦ mem_spinHasInfinite m n hr.le

theorem spinRadii_allInfinite (m n : ℕ) :
    spinRadii m n spinAllInfinite = positiveRadii (AllInfinite m n) closedUnion := by
  ext r
  exact and_congr_right fun hr ↦ mem_spinAllInfinite m n hr.le

theorem spinRadii_hasDense (m n : ℕ) :
    spinRadii m n spinHasDense = positiveRadii (HasDense m n) closedUnion := by
  ext r
  exact and_congr_right fun hr ↦ mem_spinHasDense m n hr.le

theorem spinRadii_allDense (m n : ℕ) :
    spinRadii m n spinAllDense = positiveRadii (AllDense m n) closedUnion := by
  ext r
  exact and_congr_right fun hr ↦ mem_spinAllDense m n hr.le

/-- The all-infinite locus cuts each admissible encoded ray in a closed upper ray. -/
theorem spinRadii_allInfinite_eq_Ici (h : Admissible m n) :
    spinRadii m n spinAllInfinite = Ici (superRadius m n) := by
  rw [spinRadii_allInfinite]
  ext r
  rw [positiveRadii, mem_ofPred_eq, allInfinite_closedUnion_iff h, mem_Ici]
  exact and_iff_right_of_imp fun hr ↦ by linarith [two_le_superRadius h]

end TDCSG.Supercritical
