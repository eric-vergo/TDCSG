/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordCover
public import TDCSG.Family.WordCube

/-!
# Finite covers on the faces of a parallelepiped

Each starting face admits a finite word cover for translation by the remaining
displacement.
-/

@[expose] public section

open Set

namespace TDCSG.Family

/-- The face spanned by `v` and `w` from the seed `p`. -/
def cubeFace (p v w : ℂ) : Set ℂ :=
  {z | ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ z = p + a • v + b • w}

/-- A finite cover translates each starting face to its opposite face. The displacement
`d` lies in the parallelogram spanned by `v` and `w` and has infinite order modulo their
integer span. -/
structure SplitCube (n : ℕ) (r : ℝ) (M : ℕ) (p v w d : ℂ) : Prop where
  /-- At most `M` words translate the face spanned by `w` and `d` by `v`. -/
  face_v : HasWordCover n r M (cubeFace p w d) v
  /-- At most `M` words translate the face spanned by `v` and `d` by `w`. -/
  face_w : HasWordCover n r M (cubeFace p v d) w
  /-- At most `M` words translate the face spanned by `v` and `w` by `d`. -/
  face_d : HasWordCover n r M (cubeFace p v w) d
  /-- The displacement `d` lies in the parallelogram spanned by the side vectors. -/
  exists_smul_add_smul : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w
  /-- No positive multiple of `d` belongs to the integer span of the side vectors. -/
  nat_smul_ne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w

/-- A split cube with two side displacements of total norm at least `ε`. -/
def HasSplitCube (n : ℕ) (r : ℝ) (M : ℕ) (ε : ℝ) : Prop :=
  ∃ p v w d, ε ≤ ‖v‖ + ‖w‖ ∧ SplitCube n r M p v w d

/-- The seed belongs to every starting face. -/
theorem self_mem_cubeFace (p v w : ℂ) : p ∈ cubeFace p v w :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- Exchanging the spanning vectors leaves the face unchanged. -/
theorem cubeFace_comm (p v w : ℂ) : cubeFace p v w = cubeFace p w v := by
  have h (v w : ℂ) : cubeFace p v w ⊆ cubeFace p w v := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, add_right_comm _ _ _⟩
  exact subset_antisymm (h v w) (h w v)

/-- The edge along the first spanning vector belongs to the face. -/
theorem segment_subset_cubeFace (p v w : ℂ) :
    segment ℝ p (p + v) ⊆ cubeFace p v w := by
  rw [segment_eq_image']
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, 0, ha, by simp, by simp⟩

/-- The displacement across the base face is nonzero. -/
theorem SplitCube.displacement_ne_zero {n M : ℕ} {r : ℝ} {p v w d : ℂ}
    (h : SplitCube n r M p v w d) : d ≠ 0 := by
  intro hd
  exact h.nat_smul_ne 1 one_pos 0 0 (by simp [hd])

private theorem wordValid_on_segment {n : ℕ} {r : ℝ} {A : List Letter} {p q : ℂ}
    (hp : WordValid n r A p p) (hq : WordValid n r A q q) {t : ℝ} (ht : t ∈ Icc 0 1) :
    WordValid n r A (p + t • (q - p)) (p + t • (q - p)) := by
  have hvalid : WordValid n r A p q := by
    induction A generalizing p q with
    | nil => trivial
    | cons l A ih => exact ⟨hp.1, hq.1, ih hp.2.2 hq.2.2⟩
  apply wordValid_self_of_mem_segment hvalid
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

/-- A single word valid at the four vertices covers the entire face. -/
theorem WordFace.hasWordCover {n : ℕ} {r : ℝ} {p u v w : ℂ} {A : List Letter}
    (h : WordFace n r p u v w A) : HasWordCover n r 1 (cubeFace p v w) u := by
  classical
  refine ⟨{A}, by simp, ?_⟩
  rintro _ ⟨x, y, hx, hy, rfl⟩
  have hbottom := wordValid_on_segment h.base h.first hx
  rw [add_sub_cancel_left] at hbottom
  have htop := wordValid_on_segment h.second (add_right_comm p v w ▸ h.both) hx
  rw [add_sub_cancel_left, add_right_comm p w] at htop
  have hvalid := wordValid_on_segment hbottom htop hy
  rw [add_sub_cancel_left] at hvalid
  exact ⟨A, Finset.mem_singleton_self A, h.translate, hvalid⟩

/-- A word cube gives a split cube with singleton covers. -/
theorem WordCube.toSplitCube {n : ℕ} {r : ℝ} {p v w d : ℂ} {A B D : List Letter}
    (h : WordCube n r p v w d A B D) : SplitCube n r 1 p v w d :=
  ⟨h.face_v.hasWordCover, h.face_w.hasWordCover, h.face_d.hasWordCover,
    h.exists_smul_add_smul, h.nat_smul_ne⟩

/-- A word cube gives a split cube of the same width with singleton covers. -/
theorem HasWordCube.hasSplitCube {n : ℕ} {r ε : ℝ} (h : HasWordCube n r ε) :
    HasSplitCube n r 1 ε := by
  obtain ⟨p, v, w, d, A, B, D, hwidth, hcube⟩ := h
  exact ⟨p, v, w, d, hwidth, hcube.toSplitCube⟩

/-- A split cube remains valid at larger radii. -/
theorem HasSplitCube.mono {n M : ℕ} {r r' ε : ℝ} (h : HasSplitCube n r M ε)
    (hr : r ≤ r') : HasSplitCube n r' M ε := by
  obtain ⟨p, v, w, d, hwidth, hc⟩ := h
  exact ⟨p, v, w, d, hwidth, hc.face_v.mono hr, hc.face_w.mono hr, hc.face_d.mono hr,
    hc.exists_smul_add_smul, hc.nat_smul_ne⟩

/-- A split cube remains valid with a larger word bound. -/
theorem HasSplitCube.mono_card {n M M' : ℕ} {r ε : ℝ} (h : HasSplitCube n r M ε)
    (hM : M ≤ M') : HasSplitCube n r M' ε := by
  obtain ⟨p, v, w, d, hwidth, hc⟩ := h
  exact ⟨p, v, w, d, hwidth, hc.face_v.mono_card hM, hc.face_w.mono_card hM,
    hc.face_d.mono_card hM, hc.exists_smul_add_smul, hc.nat_smul_ne⟩

end TDCSG.Family

end
