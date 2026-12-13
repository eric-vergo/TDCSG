/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TripleReplay
import TDCSG.CriticalRadius.OrbitQuotient
import TDCSG.DiskUnion
import TDCSG.Walls.FiniteErrors

/-!
# Finiteness of synchronized triple orbits

A short displacement between two copies of the same orientation would have
to admit opposite disk cuts. Otherwise replay gives a whole unbounded ray.
There are only finitely many orientations for a common finite rotation order.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Triple

variable {n : ℕ} {r : ℝ} {P X : Fin 3 → ℂ} {δ a : ℂ}

private theorem advance (hn : 1 < n) (hP : Sync n r P) (hX : Function.Injective X)
    (hδ : Small r X δ) (hc : ¬ Cut r X δ)
    (h₀ : Attains n r P (fun i ↦ X i + a))
    (h₁ : Attains n r P (fun i ↦ X i + (a + δ))) :
    Attains n r P (fun i ↦ X i + (a + δ + δ)) := by
  obtain ⟨w, hw⟩ := h₀.between h₁
  have hs : Attains n r P (fun i ↦ X i + δ + a) := by
    simpa only [add_right_comm (X _) δ a, add_assoc] using h₁
  obtain ⟨u, b, -, -, he, ht⟩ := replay hn hP hX hδ hc a h₀ hs w
  have hu (i) : u * X i + b = X i + (a + δ) := (he i).symm.trans (hw i)
  have hu' : u = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hX.ne (by decide : (0 : Fin 3) ≠ 1)))
    linear_combination hu 0 - hu 1
  simp only [hu', one_mul, add_right_comm (X _) δ b] at hu ht
  rw [add_left_cancel (hu 0)] at ht
  simpa only [add_assoc] using ht

private theorem bound (h : Attains n r P X) : ‖X 0‖ ≤ max ‖P 0‖ (1 + r) := by
  obtain ⟨g, hg⟩ := h
  rw [← hg]
  by_cases hp : P 0 ∈ diskUnion r r
  · have h := norm_le_of_mem_diskUnion (apply_mem_diskUnion g.property hp)
    rw [max_self] at h
    exact h.trans (le_max_right ..)
  · rw [apply_eq_of_notMem_diskUnion g.property hp]
    exact le_max_left ..

private theorem cut_of_shift (hn : 1 < n) (hP : Sync n r P) (hX : Function.Injective X)
    (hδ : Small r X δ) (hne : δ ≠ 0)
    (h₀ : Attains n r P (fun i ↦ X i + a))
    (h₁ : Attains n r P (fun i ↦ X i + (a + δ))) : Cut r X δ := by
  by_contra hc
  let Y (m : ℕ) (i : Fin 3) := X i + (a + m * δ)
  have he (m : ℕ) : Y (m + 1) = fun i ↦ X i + (a + m * δ + δ) := by
    funext i
    simp [Y, add_mul, add_assoc]
  have h (m : ℕ) : Attains n r P (Y m) ∧ Attains n r P (Y (m + 1)) := by
    induction m with
    | zero => simp [Y, h₀, h₁]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have ht := ih.2
      rw [he] at ht
      have hh := advance hn hP hX hδ hc (a := a + m * δ) ih.1 ht
      rw [he]
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hh
  obtain ⟨m, hm⟩ := exists_nat_gt ((max ‖P 0‖ (1 + r) + ‖X 0 + a‖) / ‖δ‖)
  rw [div_lt_iff₀ (norm_pos_iff.mpr hne)] at hm
  have hh := norm_sub_le (Y m 0) (X 0 + a)
  rw [show Y m 0 - (X 0 + a) = m * δ by unfold Y; abel, norm_mul, Complex.norm_natCast] at hh
  linarith [bound (h m).1]

/-- There are only finitely many reachable translations of a fixed triple. -/
theorem Sync.finite_offsets (hn : 1 < n) (hP : Sync n r P) (hX : Function.Injective X) :
    {a : ℂ | Attains n r P (fun i ↦ X i + a)}.Finite := by
  obtain ⟨ε, hε, hs⟩ := exists_small r X
  obtain ⟨η, hη, hc⟩ := exists_no_opposite_cuts r hX
  let S := {a : ℂ | Attains n r P (fun i ↦ X i + a)}
  let R := max ‖P 0‖ (1 + r) + ‖X 0‖
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls
    (half_pos (lt_min hε hη))
  have hu (x : ℂ) : (S ∩ ball x (min ε η / 2)).Subsingleton := by
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    by_contra hne
    have hd : ‖b - a‖ < min ε η := by
      rw [← dist_eq_norm]
      linarith [dist_triangle b x a, mem_ball.mp hb', mem_ball.mp ha', dist_comm x a]
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
    have h₃ : ‖-(b - a)‖ < ε := by rwa [norm_neg]
    have hnz := sub_ne_zero.mpr (Ne.symm hne)
    apply hc (b - a) h₂
    constructor
    · apply cut_of_shift hn hP hX (hs _ h₁) hnz (a := a) ha
      rwa [add_sub_cancel]
    · apply cut_of_shift hn hP hX (hs _ h₃) (neg_ne_zero.mpr hnz) (a := b) hb
      rwa [neg_sub, add_sub_cancel]
  refine (ht.biUnion (fun x _ ↦ (hu x).finite)).subset ?_
  intro a ha
  have hb : a ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    have hh := norm_sub_le (X 0 + a) (X 0)
    rw [add_sub_cancel_left] at hh
    exact hh.trans (add_le_add_left (bound ha) _)
  obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.mp (hcov hb)
  exact mem_iUnion₂.mpr ⟨x, hx, ha, hx'⟩

/-- The ordered orbit of a synchronized triple of distinct sites is finite
whenever the two disks have the same order `n ≥ 2` and common radius. -/
theorem Sync.finite_range (hn : 1 < n) (hP : Sync n r P) (h : Function.Injective P) :
    (range fun g : GG n n r r ↦ fun i ↦ g.val (P i)).Finite := by
  let T (u : ℂ) := {a : ℂ | Attains n r P (fun i ↦ u * P i + a)}
  have hT (u : ℂ) (hu : u ∈ {α : ℂ | α ^ n = 1}) : (T u).Finite := by
    have hu' : u ≠ 0 := by
      intro he
      change u ^ n = 1 at hu
      rw [he, zero_pow (by omega : n ≠ 0)] at hu
      exact zero_ne_one hu
    exact hP.finite_offsets hn (X := fun i ↦ u * P i)
      (fun _ _ hij ↦ h (mul_left_cancel₀ hu' hij))
  let F (u a : ℂ) (i : Fin 3) := u * P i + a
  have hf := (finite_setOf_pow_eq_one (by omega : n ≠ 0)).biUnion
    fun u hu ↦ (hT u hu).image (F u)
  refine hf.subset ?_
  rintro _ ⟨g, rfl⟩
  have hs : Small r P 0 := by
    intro i j hij
    rw [norm_zero]
    exact sub_pos.mpr hij
  have hc : ¬ Cut r P 0 := by
    rintro ⟨c, h'⟩
    obtain ⟨ha, hb⟩ := h' 0
    rw [add_zero] at hb
    exact ha.not_gt hb
  have ha : Attains n r P P := ⟨1, fun _ ↦ rfl⟩
  obtain ⟨w, rfl⟩ := FiniteErrors.exists_wordPerm_eq g
  obtain ⟨u, b, -, hu, he, ht⟩ := replay hn hP h hs hc 0 (by simpa using ha)
    (by simpa using ha) w
  simp only [add_zero] at he ht
  refine mem_iUnion₂.mpr ⟨u, hu, b, ht, ?_⟩
  funext i
  exact (he i).symm.trans (FiniteErrors.wordPerm_apply n r w _).symm

/-- Every coordinate of the ordered triple has finite orbit. -/
theorem Sync.finite_orbit (hn : 1 < n) (hP : Sync n r P) (h : Function.Injective P)
    (i : Fin 3) : (orbit n n r r (P i)).Finite := by
  refine ((hP.finite_range hn h).image (fun X ↦ X i)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩

end TDCSG.Triple
