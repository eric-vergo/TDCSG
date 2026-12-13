/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Basic

/-!
# Translation words on the faces of a parallelepiped
-/

@[expose] public section

open Set

namespace TDCSG.Family

/-- A word translates by the vector `u` and is valid at all four vertices of the face
spanned by `v` and `w` from `p`. -/
structure WordFace (n : ℕ) (r : ℝ) (p u v w : ℂ) (A : List Letter) : Prop where
  /-- The word acts globally as translation by `u`. -/
  translate : ∀ z, globalWord n A z = z + u
  /-- The word is valid at the base vertex. -/
  base : WordValid n r A p p
  /-- The word is valid at the vertex offset by `v`. -/
  first : WordValid n r A (p + v) (p + v)
  /-- The word is valid at the vertex offset by `w`. -/
  second : WordValid n r A (p + w) (p + w)
  /-- The word is valid at the vertex offset by `v + w`. -/
  both : WordValid n r A (p + v + w) (p + v + w)

/-- Each word realizes a translation on the face spanned by the other two displacements.
The displacement `d` lies in the parallelogram spanned by `v` and `w` and has infinite
order modulo their integer span. -/
structure WordCube (n : ℕ) (r : ℝ) (p v w d : ℂ) (A B D : List Letter) : Prop where
  /-- The word for `v` is valid on the face spanned by `w` and `d`. -/
  face_v : WordFace n r p v w d A
  /-- The word for `w` is valid on the face spanned by `v` and `d`. -/
  face_w : WordFace n r p w v d B
  /-- The word for `d` is valid on the face spanned by `v` and `w`. -/
  face_d : WordFace n r p d v w D
  /-- The displacement `d` lies in the parallelogram spanned by the side vectors. -/
  exists_smul_add_smul : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w
  /-- No positive multiple of `d` belongs to the integer span of the side vectors. -/
  nat_smul_ne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w

/-- There are words on three faces whose two side displacements have total norm at least
`ε`. -/
def HasWordCube (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ (p v w d : ℂ) (A B D : List Letter), ε ≤ ‖v‖ + ‖w‖ ∧
    WordCube n r p v w d A B D

end TDCSG.Family

end
