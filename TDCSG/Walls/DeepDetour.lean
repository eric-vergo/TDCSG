/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridDeepWalk
public import TDCSG.Walls.DeepPentagon

/-!
# Bounded detours through the middle levels

A two-edge excursion through level one or four can be replaced by zero,
two or four unit steps between levels two and three. This gives a uniform
radius bound along a walk of arbitrary length.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

/-- Either a stationary walk or a pair of middle-level unit steps. -/
def DeepPair (u : ℂ) (B : ℝ) (a c : Label) : Prop :=
  a = c ∨ ∃ b, DeepNeighbor u B a b ∧ DeepNeighbor u B b c

/-- A walk of zero, two or four unit steps, all through middle levels. -/
def DeepBypass (u : ℂ) (B : ℝ) (a c : Label) : Prop :=
  ∃ m, DeepPair u B a m ∧ DeepPair u B m c

theorem GridNeighbor.symm {u : ℂ} {B : ℝ} {a b : Label} (h : GridNeighbor u B a b) :
    GridNeighbor u B b a := by
  obtain ⟨ha, hb, i, h⟩ := h
  exact ⟨hb, ha, i, h.symm⟩

theorem DeepNeighbor.symm {u : ℂ} {B : ℝ} {a b : Label} (h : DeepNeighbor u B a b) :
    DeepNeighbor u B b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem DeepPair.symm {u : ℂ} {B : ℝ} {a b : Label} (h : DeepPair u B a b) :
    DeepPair u B b a := by
  rcases h with h | ⟨c, h, h'⟩
  · exact .inl h.symm
  · exact .inr ⟨c, h'.symm, h.symm⟩

theorem DeepBypass.symm {u : ℂ} {B : ℝ} {a b : Label} (h : DeepBypass u B a b) :
    DeepBypass u B b a := by
  obtain ⟨c, h, h'⟩ := h
  exact ⟨c, h'.symm, h.symm⟩

private theorem DeepPair.bypass {u : ℂ} {B : ℝ} {a b : Label} (h : DeepPair u B a b) :
    DeepBypass u B a b := ⟨b, h, .inl rfl⟩

private theorem DeepPair.walk {u : ℂ} {B : ℝ} {a b : Label} (h : DeepPair u B a b) :
    Relation.ReflTransGen (DeepNeighbor u B) a b := by
  rcases h with rfl | ⟨c, h, h'⟩
  · exact .refl
  · exact (Relation.ReflTransGen.single h).tail h'

private theorem grid_of_slice {u : ℂ} {B : ℝ} {a : Label}
    (hs : internal a + u ∈ cubeSlice (weight a : ℝ)) (hp : ‖proj a‖ ≤ B) :
    InGridBall u B a := ⟨(exists_gridClosed_iff u a).mpr hs, hp⟩

private theorem basis_bound (a : Label) (i : Fin 5) :
    ‖proj (a + basis i)‖ ≤ ‖proj a‖ + 1 := by
  rw [map_add, proj_basis]
  simpa using norm_add_le (proj a) (dir i)

private theorem low_pair {u : ℂ} {B : ℝ} {b : Label} (hb : InGridBall u B b)
    (hw : weight b = 1) {i j : Fin 5}
    (hi : InGridBall u (B + 2) (b + basis i)) (hj : InGridBall u (B + 2) (b + basis j))
    (hs : internal b + u + dir i ^ 2 + dir j ^ 2 ∈ cubeSlice 3) :
    DeepPair u (B + 2) (b + basis i) (b + basis j) := by
  have ht : InGridBall u (B + 2) (b + basis i + basis j) := by
    apply grid_of_slice
    · rw [internal_add, internal_add, internal_basis, internal_basis, map_add, map_add,
        weight_basis, weight_basis, hw, show (1 + 1 + 1 : ℤ) = 3 by decide, Int.cast_ofNat,
        add_right_comm _ (dir j ^ 2) u, add_right_comm _ (dir i ^ 2) u]
      exact hs
    · linarith [basis_bound (b + basis i) j, basis_bound b i, hb.2]
  have hd (k : Fin 5) : Deep (b + basis k) := Or.inl (by rw [map_add, hw, weight_basis]; decide)
  have hd' : Deep (b + basis i + basis j) :=
    Or.inr (by rw [map_add, map_add, hw, weight_basis, weight_basis]; decide)
  exact .inr ⟨_, ⟨⟨hi, ht, j, .inl rfl⟩, hd i, hd'⟩,
    ⟨⟨ht, hj, i, .inr (add_right_comm _ _ _)⟩, hd', hd j⟩⟩

private theorem low_bypass {u : ℂ} {B : ℝ} {b : Label} (hb : InGridBall u B b)
    (hw : weight b = 1) {i j : Fin 5}
    (hi : InGridBall u (B + 2) (b + basis i)) (hj : InGridBall u (B + 2) (b + basis j)) :
    DeepBypass u (B + 2) (b + basis i) (b + basis j) := by
  have hs : internal b + u ∈ cubeSlice 1 := by
    have h : internal b + u ∈ cubeSlice (weight b : ℝ) := (exists_gridClosed_iff u b).mp hb.1
    simpa [hw] using h
  have hh (r : Fin 5) (hr : InGridBall u (B + 2) (b + basis r))
      (hr' : InGridBall u (B + 2) (b + basis (r + 2))) :
      DeepBypass u (B + 2) (b + basis r) (b + basis (r + 2)) := by
    rcases le_total ((internal b + u) * conj (dir ((r + 1) + (r + 1)))).re ((φ - 1) / 2)
      with he | he
    · have hm : InGridBall u (B + 2) (b + basis (r + 1)) := by
        apply grid_of_slice
        · rw [internal_add, internal_basis, add_right_comm, map_add, weight_basis, hw,
            show (1 + 1 : ℤ) = 2 by decide, Int.cast_ofNat]
          exact cubeSlice_two_of_middle hs _ he
        · linarith [basis_bound b (r + 1), hb.2]
      exact ⟨_, low_pair hb hw hr hm (cubeSlice_three_of_adjacent hs r),
        low_pair hb hw hm hr' (by simpa [add_assoc] using cubeSlice_three_of_adjacent hs (r + 1))⟩
    · exact (low_pair hb hw hr hr' (cubeSlice_three_of_middle hs r he)).bypass
  have h : ∀ i j : Fin 5, i = j ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide
  rcases h i j with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, .inl rfl, .inl rfl⟩
  · exact (low_pair hb hw hi hj (cubeSlice_three_of_adjacent hs i)).bypass
  · exact (low_pair hb hw hj hi (cubeSlice_three_of_adjacent hs j)).bypass.symm
  · exact hh i hi hj
  · exact (hh j hj hi).symm

private theorem level_one {u : ℂ} {B : ℝ} {a b c : Label} (ha : Deep a) (hw : weight b = 1)
    (hc : Deep c) (hab : GridNeighbor u B a b) (hbc : GridNeighbor u B b c) :
    DeepBypass u (B + 2) a c := by
  have he {d : Label} (hd : Deep d) (h : GridNeighbor u B b d) : ∃ i, d = b + basis i := by
    obtain ⟨i, hi | hi⟩ := h.2.2
    · exact ⟨i, hi⟩
    · rw [hi, map_add, weight_basis] at hw
      unfold Deep at hd
      omega
  obtain ⟨i, rfl⟩ := he ha hab.symm
  obtain ⟨j, rfl⟩ := he hc hbc
  exact low_bypass hbc.1 hw (hab.mono (by linarith : B ≤ B + 2)).1
    (hbc.mono (by linarith : B ≤ B + 2)).2.1

private def reflect (a : Label) : Label := (fun _ ↦ 1 : Label) - a

private theorem reflect_weight (a : Label) : weight (reflect a) = 5 - weight a := by
  rw [reflect, map_sub, weight_apply (fun _ ↦ 1 : Label)]
  simp

private theorem reflect_deep {a : Label} (ha : Deep a) : Deep (reflect a) := by
  unfold Deep at ha ⊢
  rw [reflect_weight]
  omega

private theorem reflect_ball {u : ℂ} {B : ℝ} {a : Label} (ha : InGridBall u B a) :
    InGridBall (-u) B (reflect a) := by
  obtain ⟨⟨x, hx⟩, hp⟩ := ha
  refine ⟨⟨-x, fun i ↦ ?_⟩, ?_⟩
  · have h : gridHeight (-u) (-x) i = -gridHeight u x i := by
      unfold gridHeight
      rw [neg_mul, neg_mul, neg_re, neg_re]; ring
    simp only [reflect, Pi.sub_apply, Int.cast_sub, Int.cast_one, h]
    constructor <;> linarith [hx i]
  · have hz : proj (fun _ ↦ 1 : Label) = 0 := by
      simp only [proj_apply, Int.cast_one, one_mul, dir]
      rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
    rw [reflect, map_sub, hz, zero_sub, norm_neg]
    exact hp

private theorem reflect_step {u : ℂ} {B : ℝ} {a b : Label} (h : GridNeighbor u B a b) :
    GridNeighbor (-u) B (reflect a) (reflect b) := by
  obtain ⟨ha, hb, i, hi⟩ := h
  refine ⟨reflect_ball ha, reflect_ball hb, i, ?_⟩
  rcases hi with rfl | rfl
  · right; unfold reflect; abel
  · left; unfold reflect; abel

private theorem reflect_pair {u : ℂ} {B : ℝ} {a b : Label} (h : DeepPair u B a b) :
    DeepPair (-u) B (reflect a) (reflect b) := by
  rcases h with rfl | ⟨c, ⟨h, ha, hc⟩, ⟨h', -, hb⟩⟩
  · exact .inl rfl
  · exact .inr ⟨_, ⟨reflect_step h, reflect_deep ha, reflect_deep hc⟩,
      ⟨reflect_step h', reflect_deep hc, reflect_deep hb⟩⟩

/-- An excursion through an outer level admits a bypass of at most four
middle-level steps, in the ball enlarged by two. -/
theorem deepBypass {u : ℂ} (hu : GenericShift u) {B : ℝ} {a b c : Label}
    (ha : Deep a) (hb : ¬Deep b) (hc : Deep c)
    (hab : GridNeighbor u B a b) (hbc : GridNeighbor u B b c) : DeepBypass u (B + 2) a c := by
  obtain ⟨x, hx⟩ := hbc.1.1
  obtain ⟨hl, hh⟩ := hu.gridClosed_weight hx
  unfold Deep at hb
  rcases (show weight b = 1 ∨ weight b = 4 by omega) with hw | hw
  · exact level_one ha hw hc hab hbc
  · have he : weight (reflect b) = 1 := by rw [reflect_weight, hw]; decide
    obtain ⟨d, hd, hd'⟩ := level_one (reflect_deep ha) he (reflect_deep hc)
      (reflect_step hab) (reflect_step hbc)
    exact ⟨reflect d, by simpa [reflect] using reflect_pair hd,
      by simpa [reflect] using reflect_pair hd'⟩

/-- A middle-level walk replacing one two-step outer-level excursion. -/
theorem deepDetour {u : ℂ} (hu : GenericShift u) {B : ℝ} {a b c : Label}
    (ha : Deep a) (hb : ¬Deep b) (hc : Deep c)
    (hab : GridNeighbor u B a b) (hbc : GridNeighbor u B b c) :
    Relation.ReflTransGen (DeepNeighbor u (B + 2)) a c := by
  obtain ⟨_, h, h'⟩ := deepBypass hu ha hb hc hab hbc
  exact h.walk.trans h'.walk

/-- Middle-level labels in a ball connect by an alternating walk through
levels two and three, with a uniform enlargement of the ball. -/
theorem deepWalk {u : ℂ} (hu : GenericShift u) {B : ℝ} {a c : Label} (ha : Deep a) (hc : Deep c)
    (h₁ : InGridBall u B a) (h₂ : InGridBall u B c) :
    Relation.ReflTransGen (DeepNeighbor u (B + 12)) a c := by
  rw [show B + 12 = B + 10 + 2 by ring]
  exact reduce_gridWalk hu (by linarith : B + 10 ≤ B + 10 + 2)
    (fun h₃ h₄ h₅ ↦ deepDetour hu h₃ h₄ h₅) ha hc (gridWalk h₁ h₂)

end TDCSG.Five.Label

end
