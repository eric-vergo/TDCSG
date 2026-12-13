/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridTiling
public import TDCSG.Walls.ModelSet
import all TDCSG.Walls.ModelSet
import all TDCSG.Walls.ModelDensity
import all TDCSG.Walls.PenroseSlice
import all TDCSG.Walls.CycleGeometry

/-!
# Separation and aperiodicity of the Penrose point sets

The four weight layers give a single bounded lift after dilation by five.
This controls differences and excludes every nonconstant infinite progression.
-/

@[expose] public section

open Filter Topology Metric
open scoped Pointwise

namespace TDCSG.Five.Label

/-- The base corner of a covering tile is at distance at most two. -/
theorem RhombTiling.relativelyDense {S : Set ℂ} (h : RhombTiling S) : RelativelyDense S := by
  refine ⟨2, by norm_num, fun z ↦ ?_⟩
  obtain ⟨_, ⟨w, i, j, -, hw, rfl⟩, hz⟩ := h.covers z
  exact ⟨w, hw (by simp [rhombVertices]),
    by simpa [mem_closedBall, dist_eq_norm] using gridRhomb_subset_closedBall _ _ _ hz⟩

private def dilate (S : Set ℂ) : Set ℂ := (fun z : ℂ ↦ 5 * z) '' S

private theorem lift_window_point {u z : ℂ} (hu : GenericShift u) (hz : z ∈ penroseWindow u) :
    ∃ a : Label, weight a = 0 ∧ proj a = 5 * z ∧ ‖internal a‖ ≤ 5 * (5 + ‖u‖) := by
  obtain ⟨a, rfl, t, ht, -, he⟩ := (hu.mem_penroseWindow_iff z).mp hz
  obtain ⟨hw, hp, hi⟩ := ones_data
  refine ⟨(5 : ℕ) • a - weight a • (fun _ ↦ 1 : Label), ?_, ?_, ?_⟩
  · rw [map_sub, map_nsmul, map_zsmul, hw, nsmul_eq_mul, zsmul_eq_mul]
    norm_num
    ring
  · rw [map_sub, map_nsmul, map_zsmul, hp, smul_zero, sub_zero, nsmul_eq_mul, Nat.cast_ofNat]
  · have hb : ‖realInternal t‖ ≤ 5 := by
      unfold realInternal
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin 5, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul, norm_pow, norm_dir, one_pow, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (ht i).1]
          exact (ht i).2.le
        _ = 5 := by simp
    rw [internal_sub, internal_nsmul, internal_zsmul, hi, mul_zero, sub_zero, norm_mul,
      Complex.norm_natCast, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := (norm_sub_le (realInternal t) u).trans (add_le_add_left hb ‖u‖)
    rwa [he, add_sub_cancel_right] at h

private theorem GenericShift.lift {u : ℂ} (hu : GenericShift u) :
    BoundedLift (dilate (penroseWindow u)) (5 * (5 + ‖u‖)) := by
  rintro _ ⟨z, hz, rfl⟩
  exact lift_window_point hu hz

private theorem side_lift (k : ℕ) : BoundedLift (dilate (penroseSide k)) 30 := by
  rintro _ ⟨z, hz, rfl⟩
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hg, ⟨hε, he⟩, hh⟩ := (frequently_genericShift.and_eventually
    ((hp.and hl).and hz)).exists
  have hu : GenericShift ((-1 : ℂ) ^ k * ε) := by
    rcases Nat.even_or_odd k with h | h
    · simpa only [h.neg_one_pow, one_mul] using hg
    · simpa only [h.neg_one_pow, neg_one_mul] using hg.neg
  obtain ⟨a, hw, he', hi⟩ := lift_window_point hu hh
  refine ⟨a, hw, he', hi.trans ?_⟩
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hε]
  linarith

private theorem no_progression {S : Set ℂ} {B : ℝ} (hl : BoundedLift (dilate S) B)
    {x t : ℂ} (h : ∀ n : ℕ, x + n • t ∈ S) : t = 0 := by
  have hx : x ∈ S := by simpa using h 0
  have hm (n : ℕ) : n • (5 * t) ∈ dilate S - dilate S := by
    have hs := Set.sub_mem_sub (s := dilate S) (t := dilate S)
      (show 5 * (x + n • t) ∈ dilate S from ⟨_, h n, rfl⟩)
      (show 5 * x ∈ dilate S from ⟨_, hx, rfl⟩)
    simpa only [mul_add, add_sub_cancel_left, mul_smul_comm] using hs
  obtain ⟨a, ha, hp, -⟩ := hl.sub _ (show 5 * t ∈ dilate S - dilate S by simpa using hm 1)
  suffices hi : internal a = 0 by
    rw [internal_inj_zero ha hi, map_zero] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (by norm_num)
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt ((B + B) / ‖internal a‖)
  obtain ⟨b, hb, he, hi⟩ := hl.sub _ (hm n)
  have he' : b = n • a := eq_of_weight_proj (by rw [map_nsmul, ha, smul_zero, hb])
    (by rw [map_nsmul, hp, he])
  rw [he', internal_nsmul, norm_mul, Complex.norm_natCast] at hi
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn').not_ge hi

private theorem aperiodic {S : Set ℂ} {B : ℝ} (ht : RhombTiling S)
    (hl : BoundedLift (dilate S) B) : IsAperiodic S := by
  intro t h
  obtain ⟨R, -, hd⟩ := ht.relativelyDense
  obtain ⟨x, hx, -⟩ := hd 0
  apply no_progression hl (x := x)
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [succ_nsmul, ← add_assoc]; exact (h _).mp ih

private theorem delone_meyer {S : Set ℂ} {B : ℝ} (ht : RhombTiling S)
    (hl : BoundedLift (dilate S) B) : IsDelone S ∧ IsMeyer S := by
  refine ⟨⟨ht.relativelyDense, Exterior.discrete_of_dilate hl.discrete
    (fun z hz ↦ ⟨z, hz, rfl⟩)⟩, ht.relativelyDense, Exterior.discrete_of_dilate hl.sub.discrete ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (mul_sub _ _ _).symm⟩

theorem GenericShift.penroseWindow_progression {u x t : ℂ} (hu : GenericShift u)
    (h : ∀ n : ℕ, x + n • t ∈ penroseWindow u) : t = 0 :=
  no_progression hu.lift h

theorem penroseSide_progression (k : ℕ) {x t : ℂ}
    (h : ∀ n : ℕ, x + n • t ∈ penroseSide k) : t = 0 :=
  no_progression (side_lift k) h

theorem GenericShift.penroseWindow_aperiodic {u : ℂ} (hu : GenericShift u) :
    IsAperiodic (penroseWindow u) :=
  aperiodic hu.rhombTiling hu.lift

theorem penroseSide_aperiodic (k : ℕ) : IsAperiodic (penroseSide k) :=
  aperiodic (penroseSide_rhombTiling k) (side_lift k)

theorem GenericShift.penroseWindow_delone_meyer {u : ℂ} (hu : GenericShift u) :
    IsDelone (penroseWindow u) ∧ IsMeyer (penroseWindow u) :=
  delone_meyer hu.rhombTiling hu.lift

theorem penroseSide_delone_meyer (k : ℕ) :
    IsDelone (penroseSide k) ∧ IsMeyer (penroseSide k) :=
  delone_meyer (penroseSide_rhombTiling k) (side_lift k)

end TDCSG.Five.Label

end
