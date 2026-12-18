/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ThinWall
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Open barriers for fivefold paths and their finite first-hit sets -/

@[expose] public noncomputable section

open Set Filter Metric TDCSG.CriticalRadius
open scoped goldenRatio Topology

namespace TDCSG.ThinWall.WallPrice

/-- Four signed readings at five angles with five possible integer offsets. -/
abbrev Index := Fin 5 × Fin 4 × Fin 5

/-- The two signs of the two multipliers testing the integral coefficients. -/
def scale : Fin 4 → ℝ := ![1, -1, φ - 1, -(φ - 1)]

theorem scale_bounds (k : Fin 4) : scale k ≠ 0 ∧ |scale k| ≤ 1 := by
  have h := Real.one_lt_goldenRatio
  have h' := Real.goldenRatio_lt_two
  fin_cases k <;> norm_num [scale, abs_le] <;> constructor <;> first | linarith | constructor <;>
    linarith

/-- Circle coordinate that tests one of the parallel families of lines. -/
def phase (i : Index) (z : ℂ) : AddCircle (1 : ℝ) :=
  ↑(scale i.2.1 * proj i.1 z - (i.2.2.val : ℝ) * φ)

theorem continuous_phase (i : Index) : Continuous (phase i) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (by unfold proj; fun_prop)

private lemma late {ε : ℝ} (hε : 0 < ε) (c : AddCircle (1 : ℝ)) (t : ℝ) (M : ℤ) :
    ∃ N : ℤ, M < N ∧ dist (↑(t + N * φ) : AddCircle (1 : ℝ)) c < ε := by
  have hd : DenseRange (fun k : ℕ ↦ k • (φ : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using Real.goldenRatio_irrational
  let b := M + 1
  let a := (↑(t + b * φ) : AddCircle (1 : ℝ))
  obtain ⟨k, hk⟩ := hd.exists_mem_open (isOpen_ball (x := c) (ε := ε) |>.preimage
    (show Continuous (fun y ↦ a + y) by fun_prop)) ⟨c - a, by simp [hε]⟩
  refine ⟨b + k, by unfold b; omega, ?_⟩
  rw [Int.cast_add, Int.cast_natCast, add_mul, ← add_assoc, AddCircle.coe_add,
    ← nsmul_eq_mul, AddCircle.coe_nsmul]
  exact hk

private def bands (c : AddCircle (1 : ℝ)) (ε : ℝ) : Set ℝ :=
  {t | ∃ k : Fin 4, ∃ d : Fin 5,
    dist (↑(scale k * t - (d.val : ℝ) * φ) : AddCircle (1 : ℝ)) c < ε}

private lemma traps (c : AddCircle (1 : ℝ)) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Traps (bands c ε) t := by
  intro p
  have aux (k : Fin 4) (M : ℤ) :
      ∃ N : ℤ, M < N ∧ ∀ z : ℝ, t + z ∉ bands c ε → ∀ u v : ℤ,
        scale k * z = u + v * φ → v ≤ N + 4 → v < N := by
    obtain ⟨N, hN, hn⟩ := late hε c (scale k * t) M
    refine ⟨N, hN, fun z hz u v e hv ↦ lt_of_not_ge fun hv' ↦ ?_⟩
    let d : Fin 5 := ⟨(v - N).toNat, by omega⟩
    have hd : (d.val : ℝ) = v - (N : ℝ) := by
      exact_mod_cast (show (d.val : ℤ) = v - N by dsimp [d]; omega)
    apply hz
    refine ⟨k, d, ?_⟩
    rw [mul_add, e, hd, show scale k * t + (↑u + ↑v * φ) - (↑v - ↑N) * φ =
        ↑u + (scale k * t + ↑N * φ) by ring,
      AddCircle.coe_add, show ((u : ℝ) : AddCircle (1 : ℝ)) = 0 from
        (AddCircle.coe_eq_zero_iff _).mpr ⟨u, by simp⟩, zero_add]
    exact hn
  obtain ⟨A, hA, ha⟩ := aux 2 p.1
  obtain ⟨C, hC, hc⟩ := aux 3 (-p.1)
  obtain ⟨U, hU, hu⟩ := aux 0 p.2
  obtain ⟨V, hV, hv⟩ := aux 1 (-p.2)
  refine ⟨_, (finite_Ioo (-C) A).prod (finite_Ioo (-V) U),
    ⟨⟨by omega, hA⟩, by omega, hU⟩, ?_⟩
  rintro a ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩ b h₁ h₂ hz
  rw [abs_le] at h₁ h₂
  rw [show scale 2 = φ - 1 from rfl] at ha
  rw [show scale 3 = -(φ - 1) from rfl] at hc
  rw [show scale 1 = -1 from rfl] at hv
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

private lemma successor (l : Letter) (r : ℝ) (z : ℂ) :
    l.perm 5 r z = l.glob 5 z ∨ l.perm 5 r z = z := by
  by_cases hz : z ∈ closedBall l.center r
  · exact Or.inl (Letter.perm_apply_of_mem hz)
  right
  cases l
  · exact diskRotation_of_notMem hz
  · rw [Letter.perm, Equiv.Perm.inv_eq_iff_eq, permA_apply, genA]
    exact (diskRotation_of_notMem hz).symm
  · exact diskRotation_of_notMem hz
  · rw [Letter.perm, Equiv.Perm.inv_eq_iff_eq, permB_apply, genB]
    exact (diskRotation_of_notMem hz).symm

/-- A wall with a finite set of safe endpoints at an anchor can be reduced
to finitely many points for that anchor, simultaneously for all radii. -/
theorem finite_first_hits {W : Set ℂ} {a : ℂ}
    (h : (⋃ r : ℝ, component 5 r W a).Finite) :
    ∃ P ⊆ W, P.Finite ∧ ∀ D : Set ℂ, P ⊆ D → (⋃ r : ℝ, component 5 r D a).Finite := by
  let : Finite Letter := finite_univ_iff.mp (by
    refine (Set.finite_singleton Letter.bInv |>.insert Letter.b |>.insert Letter.aInv
      |>.insert Letter.a).subset ?_
    rintro (_ | _ | _ | _) _ <;> simp)
  let T := image2 (fun l : Letter ↦ l.glob 5) univ (⋃ r : ℝ, component 5 r W a)
  have ht : T.Finite := finite_univ.image2 _ h
  refine ⟨W ∩ insert a T, inter_subset_left, (ht.insert _).subset inter_subset_right,
    fun D hD ↦ h.subset (iUnion_mono fun r ↦ ?_)⟩
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w, ?_, rfl⟩
  induction w using List.reverseRecOn with
  | nil =>
    simpa [Safe, applyWord] using (show a ∉ W from fun ha ↦ hw.start (hD ⟨ha, .inl rfl⟩))
  | append_singleton w l ih =>
    have hw' := ih (fun u hu ↦ hw u (hu.trans (List.prefix_append ..)))
    rintro u hu he
    rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append w [l]) with h' | ⟨v, rfl⟩
    · exact hw' u h' he
    have hv := (List.prefix_append_right_inj w).mp hu
    have hv' : v = [] ∨ v = [l] := by
      obtain ⟨t, ht⟩ := hv
      cases v with
      | nil => exact Or.inl rfl
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at ht
        exact Or.inr (by rw [ht.1, ht.2.1])
    rcases hv' with rfl | rfl
    · exact hw'.finish (by simpa using he)
    apply hw.finish
    rw [applyWord_append] at he ⊢
    refine hD ⟨he, .inr ?_⟩
    rcases successor l r (applyWord 5 r w a) with e | e
    · exact ⟨l, mem_univ _, _, mem_iUnion.mpr ⟨r, w, hw', rfl⟩, e.symm⟩
    · exact (hw'.finish (e ▸ (show l.perm 5 r _ ∈ W from he))).elim

/-- Finitely many deletions near a prescribed family of lines suffice at one anchor. -/
theorem near_lines (c : AddCircle (1 : ℝ)) {ε : ℝ} (hε : 0 < ε) (a : ℂ) :
    ∃ P : Set ℂ, (∀ z ∈ P, ∃ i, dist (phase i z) c < ε) ∧ P.Finite ∧
      ∀ D : Set ℂ, P ⊆ D → (⋃ r : ℝ, component 5 r D a).Finite := by
  obtain ⟨P, hp, hf⟩ := finite_first_hits (finite_components (fun _ ↦ traps c hε _)
    (mem_orbit_self 5 5 0 0 a))
  refine ⟨P, fun z hz ↦ ?_, hf⟩
  obtain ⟨j, k, d, hd⟩ := mem_iUnion.mp (hp hz)
  exact ⟨(j, k, d), hd⟩

end TDCSG.ThinWall.WallPrice
