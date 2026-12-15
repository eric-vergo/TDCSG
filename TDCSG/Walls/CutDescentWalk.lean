/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentBasic

/-!
# Reading a centre walk as disk moves, and lifting a translation

At a switch we turn the old centre's frame to the edge direction and
then undo the rotation about the new centre. Conversely a valid spelling
of a translation gives a walk with bounded excursion in the internal plane.
-/

@[expose] public section

open Complex Metric Set Relation TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius

namespace TDCSG.Walls.FiniteCut

variable {z x c d : ℂ} {r : ℝ} {a b : Label}

private theorem rotate (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hx : ‖x‖ ≤ r) (j : Fin 5) : c + dir j * x ∈ orbit 5 5 r r (c + x) := by
  have h : MapsTo (diskRotation 5 c r) (orbit 5 5 r r (c + x)) (orbit 5 5 r r (c + x)) :=
    fun _ hy ↦ apply_mem_orbit (diskPerm_mem_GG_of_mem_centers hc) hy
  have hm := h.iterate (-j).val (mem_orbit_self ..)
  have he : c + x ∈ closedBall c r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hp : (zeta ^ 4) ^ (-j).val = dir j := by
    change dir 4 ^ (-j).val = _
    have hpow (k : Fin 5) (n : ℕ) : dir k ^ n = dir (n • k) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, succ_nsmul, dir_add]
    rw [hpow, (by decide : ∀ k : Fin 5, (-k).val • (4 : Fin 5) = k) j]
  rwa [iterate_diskRotation_of_mem he, iterate_rotation, Nat.cast_ofNat,
    exp_rotationAngle_five, hp, add_sub_cancel_left] at hm

private theorem across_edge (h : CenterEdge r ((z + 1) / 2) a b) :
    orbit 5 5 r r (z + 2 * (weight a : ℂ) - 2 * proj a) =
      orbit 5 5 r r (z + 2 * (weight b : ℂ) - 2 * proj b) := by
  obtain ⟨ha, ⟨j, rfl⟩, h₁, h₂⟩ := h
  let u (p : Label) := 2 * ((z + 1) / 2 - proj p)
  have hu (p : Label) (hp : InWindow r ((z + 1) / 2) p) : ‖u p‖ ≤ r := by
    rw [InWindow, norm_sub_rev] at hp
    rw [show u p = _ from rfl, norm_mul, Complex.norm_two]
    linarith
  have he : leftCenter + dir (-j) * u a = rightCenter + dir (-j) * u (a + basis j) := by
    have hj : dir (-j) * dir j = 1 := by rw [← dir_add, neg_add_cancel, dir_zero]
    simp only [leftCenter, rightCenter, u, map_add, proj_basis]
    linear_combination 2 * hj
  have hl := rotate (c := leftCenter) (by simp) (hu _ h₁) (-j)
  have hr := rotate (c := rightCenter) (by simp) (hu _ h₂) (-j)
  rw [he] at hl
  rw [map_add weight, weight_basis, ha, zero_add, Int.cast_zero, Int.cast_one,
    show z + 2 * 0 - 2 * proj a = leftCenter + u a by unfold leftCenter u; ring,
    show z + 2 * 1 - 2 * proj (a + basis j) = rightCenter + u (a + basis j) by
      unfold rightCenter u; ring]
  exact (orbit_eq_of_mem hl).symm.trans (orbit_eq_of_mem hr)

/-- Every reachable label of weight zero produces a genuine orbit point. -/
theorem mem_orbit_of_centerReach (ha : weight a = 0)
    (h : CenterReach r ((z + 1) / 2) a) : z - 2 * proj a ∈ orbit 5 5 r r z := by
  suffices orbit 5 5 r r (z + 2 * (weight a : ℂ) - 2 * proj a) = orbit 5 5 r r z by
    rw [ha, Int.cast_zero, mul_zero, add_zero] at this
    rw [← this]
    exact mem_orbit_self ..
  clear ha
  obtain ⟨b, hb, h⟩ := h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rcases hb with rfl | rfl <;> simp
  | tail _ he ih =>
    rcases centerGraph_adj.mp he with h | h
    · exact (across_edge h).symm.trans ih
    · exact (across_edge h).trans ih

private def Layer (a : Label) (c : ℂ) : Prop :=
  (weight a = 0 ∧ c = leftCenter) ∨ (weight a = 1 ∧ c = rightCenter)

private def Frame (x : ℂ) (a : Label) (c : ℂ) (j : Fin 5) (f : ℂ → ℂ) : Prop :=
  Layer a c ∧ ∀ h, 2 * (x - proj a) + h = dir j * (f h - c)

private theorem Frame.change {j : Fin 5} {f : ℂ → ℂ}
    (hf : Frame x a c j f) (ha : InWindow r x a)
    (hd : d = leftCenter ∨ d = rightCenter) (hm : f 0 ∈ closedBall d r) :
    ∃ b : Label, Frame x b d j f ∧ InWindow r x b ∧
      (a = b ∨ (centerGraph r x).Adj a b) := by
  obtain ⟨hc, he⟩ := hf
  have inWin {p : Label} (h : ∀ h, 2 * (x - proj p) + h = dir j * (f h - d)) : InWindow r x p :=
    inWindow_of_two_mul_sub_proj (by simpa only [add_zero] using h 0) hm
  rcases hd with rfl | rfl <;> rcases hc with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · exact ⟨_, ⟨.inl ⟨hw, rfl⟩, he⟩, ha, .inl rfl⟩
  · have h (u : ℂ) : 2 * (x - proj (a - basis j)) + u = dir j * (f u - leftCenter) := by
      rw [map_sub, proj_basis, leftCenter]
      simp only [rightCenter] at he
      linear_combination he u
    have hb : weight (a - basis j) = 0 := by simp [hw]
    exact ⟨_, ⟨.inl ⟨hb, rfl⟩, h⟩, inWin h, .inr
      (CenterEdge.adj ⟨hb, ⟨j, (sub_add_cancel _ _).symm⟩, inWin h, ha⟩).symm⟩
  · have h (u : ℂ) : 2 * (x - proj (a + basis j)) + u = dir j * (f u - rightCenter) := by
      rw [map_add, proj_basis, rightCenter]
      simp only [leftCenter] at he
      linear_combination he u
    exact ⟨_, ⟨.inr ⟨by simp [hw], rfl⟩, h⟩, inWin h, .inr
      (CenterEdge.adj ⟨hw, ⟨j, rfl⟩, ha, inWin h⟩)⟩
  · exact ⟨_, ⟨.inr ⟨hw, rfl⟩, he⟩, ha, .inl rfl⟩

private theorem Frame.turn {j : Fin 5} {f : ℂ → ℂ} {l : Letter}
    (hf : Frame x a l.center j f) :
    ∃ k, Frame x a l.center k (fun h ↦ l.glob 5 (f h)) := by
  obtain ⟨k, hk⟩ : ∃ k, dir k * l.factor 5 = dir j := by
    have h₁ : dir (j + 1) * Letter.factor 5 .a = dir j := by
      rw [Letter.factor, Nat.cast_ofNat, exp_rotationAngle_five, dir_add_one_mul_zeta_pow_four]
    have h₂ : dir (j - 1) * Letter.factor 5 .aInv = dir j := by
      rw [show Letter.factor 5 .aInv = dir 1 by simp [dir, zeta, Letter.factor],
        ← dir_add, sub_add_cancel]
    cases l
    exacts [⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₁⟩, ⟨_, h₂⟩]
  refine ⟨k, hf.1, fun h ↦ ?_⟩
  simp only [hf.2, Letter.glob, add_sub_cancel_left, ← mul_assoc, hk]

private theorem Frame.walk {j : Fin 5} {f : ℂ → ℂ}
    (hf : Frame x a c j f) (ha : InWindow r x a) (hb : weight b = 0)
    (hb' : InWindow r x b) {w : List Letter} (hw : WordValid 5 r w (f 0) (f 0))
    (he : ∀ h, globalWord 5 w (f h) = leftCenter + 2 * (x - proj b) + h) :
    ReflTransGen (fun p q ↦ (centerGraph r x).Adj p q ∧
      ‖internal q - internal a‖ ≤ (w.length : ℝ) + 1) a b := by
  induction w generalizing a c j f with
  | nil =>
    simp only [globalWord] at he
    have hm : f 0 ∈ closedBall leftCenter r := by
      apply (mem_closedBall_iff_inWindow (j := 0) (x := x) (n := b) ?_).mpr hb'
      rw [he, dir_zero]; ring
    obtain ⟨p, ⟨hp, h⟩, -, hstep⟩ := hf.change ha (.inl rfl) hm
    have hj : dir j = 1 := by
      simp only [he] at h
      linear_combination h 0 - h 1
    have hp' : p = b := by
      apply eq_of_weight_proj _ _
      · rcases hp with ⟨hw, -⟩ | ⟨-, h⟩
        · exact hw.trans hb.symm
        · norm_num [leftCenter, rightCenter] at h
      · have hh := h 0
        rw [he, hj] at hh
        linear_combination -hh / 2
    subst p
    rcases hstep with rfl | hadj
    · exact .refl
    · exact .single ⟨hadj, by simp [internal_dist_of_adj hadj]⟩
  | cons l w ih =>
    rw [WordValid] at hw
    obtain ⟨p, hp, hp', hs⟩ := hf.change ha (d := l.center) (by cases l <;> simp [Letter.center])
      hw.1
    obtain ⟨k, hk⟩ := hp.turn
    have hw' := ih hk hp' hw.2.2 (fun h ↦ by simpa only [globalWord] using he h)
    have hd : ‖internal p - internal a‖ ≤ 1 := by
      rcases hs with rfl | h
      · simp
      · exact (internal_dist_of_adj h).le
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    suffices ReflTransGen (fun u v ↦ (centerGraph r x).Adj u v ∧
        ‖internal v - internal a‖ ≤ (w.length : ℝ) + 1 + 1) p b by
      rcases hs with rfl | h
      · exact this
      · exact this.head ⟨h, by linarith [Nat.cast_nonneg (α := ℝ) w.length]⟩
    refine ReflTransGen.mono ?_ _ _ hw'
    rintro u v ⟨h, he⟩
    exact ⟨h, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hd)⟩

/-- A translation lifts to a centre walk in a controlled internal ball. -/
theorem walk_of_translation (ha : weight a = 0) (hb : weight b = 0)
    (ha' : InWindow r ((z + 1) / 2) a) (hb' : InWindow r ((z + 1) / 2) b)
    {w : List Letter} (hw : WordValid 5 r w (z - 2 * proj a) (z - 2 * proj a))
    (he : ∀ y, globalWord 5 w y = y + 2 * proj (a - b)) :
    ReflTransGen (fun p q ↦ (centerGraph r ((z + 1) / 2)).Adj p q ∧
      ‖internal q - internal a‖ ≤ (w.length : ℝ) + 1) a b := by
  have hf : Frame ((z + 1) / 2) a leftCenter 0 (fun h ↦ z - 2 * proj a + h) := by
    exact ⟨.inl ⟨ha, rfl⟩, fun h ↦ by rw [dir_zero, leftCenter]; ring⟩
  exact hf.walk ha' hb hb' (by simpa only [add_zero] using hw) fun h ↦ by
    rw [he, map_sub, leftCenter]; ring

end TDCSG.Walls.FiniteCut
