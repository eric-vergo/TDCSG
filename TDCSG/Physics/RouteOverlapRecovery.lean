/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6
-/
module

public import TDCSG.Physics.RouteOverlapInvolution
import Mathlib.Tactic

/-!
# Trace-preserving recovery from packed route images

A common image for both routes or two orthogonal images gives an adjoint
recovery on their span. The complementary projection completes the decoder.
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.RouteOverlap

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [DecidableEq J] [DecidableEq I] [DecidableEq Y] [Nonempty I]

/-- Route images selected from orthogonal isometric embeddings admit a
trace-preserving decoder on the entire packed space. -/
theorem exact_of_orthogonal_images (kept : Bool → X → Y) (A : Matrix X I ℂ)
    (V : J → Matrix Y I ℂ) (b : Bool → J)
    (hV : ∀ j k, (V j)ᴴ * V k = if j = k then 1 else 0)
    (hpack : ∀ r, write (kept r) * A = V (b r))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : J ⊕ Y → Matrix I Y ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact kept a (fun _ : Unit ↦ A) decode := by
  classical
  let S : Matrix Y Y ℂ := ∑ j, V j * (V j)ᴴ
  let Q : Matrix Y Y ℂ := 1 - S
  have hS (k : J) : S * V k = V k := by
    change (∑ j, V j * (V j)ᴴ) * V k = V k
    rw [Matrix.sum_mul, Finset.sum_eq_single k]
    · simp [Matrix.mul_assoc, hV]
    · intro j _ hj
      simp [Matrix.mul_assoc, hV, hj]
    · simp
  have hSS : S * S = S := by
    change S * (∑ k, V k * (V k)ᴴ) = ∑ k, V k * (V k)ᴴ
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Matrix.mul_assoc, hS]
  have hQ : Qᴴ = Q := by simp [Q, S, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  have hQQ : Q * Q = Q := by
    simp [Q, Matrix.mul_sub, Matrix.sub_mul, hSS]
  have hQV (k : J) : Q * V k = 0 := by
    simp [Q, Matrix.sub_mul, hS k]
  let i₀ : I := Classical.choice inferInstance
  let B (y : Y) : Matrix I Y ℂ := Matrix.single i₀ y 1
  let decode : J ⊕ Y → Matrix I Y ℂ := Sum.elim (fun j ↦ (V j)ᴴ) (fun y ↦ B y * Q)
  have hB : (∑ y, (B y)ᴴ * B y) = 1 := by
    simpa [B, Matrix.conjTranspose_single, Matrix.single_mul_single_same] using
      (Matrix.sum_single_one (m := Y) (α := ℂ))
  refine ⟨decode, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    change (∑ j, ((V j)ᴴ)ᴴ * (V j)ᴴ) + (∑ y, (B y * Q)ᴴ * (B y * Q)) = 1
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hQ]
    have hrest : (∑ y, (Q * (B y)ᴴ) * (B y * Q)) = Q := by
      calc
        _ = Q * (∑ y, (B y)ᴴ * B y) * Q := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.mul_assoc]
        _ = Q := by rw [hB, Matrix.mul_one, hQQ]
    rw [hrest]
    change S + (1 - S) = 1
    abel
  · intro i j u v
    have hbranch (d : J ⊕ Y) (r : Bool) :
        decode d * (a r • write (kept r)) * A =
          if d = Sum.inl (b r) then a r • 1 else 0 := by
      simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, hpack]
      cases d with
      | inl k =>
        change a r • ((V k)ᴴ * V (b r)) = _
        by_cases hk : k = b r <;> simp [hV, hk]
      | inr y =>
        change a r • ((B y * Q) * V (b r)) = _
        simp [Matrix.mul_assoc, hQV]
    have hsum (r : Bool) :
        (∑ d : J ⊕ Y, (decode d * (a r • write (kept r)) * A) i j *
          conj ((decode d * (a r • write (kept r)) * A) u v)) =
          if i = j ∧ u = v then a r * conj (a r) else 0 := by
      simp only [hbranch]
      rw [Finset.sum_eq_single (Sum.inl (b r))]
      · by_cases hij : i = j <;> by_cases huv : u = v <;>
          simp [hij, huv]
      · intro d _ hd
        simp [hd]
      · simp
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, hsum]
    split_ifs
    · exact ha
    · simp

section

variable [DecidableEq X]

omit [Fintype Y] [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq Y] [DecidableEq X] in
/-- Restricting a packed basis embedding to selected coordinates is matrix
composition with the embedding of those coordinates. -/
theorem write_comp (kept : X → Y) (ι : I → X) : write (kept ∘ ι) = write kept * write ι := by
  classical
  ext y i
  rw [Matrix.mul_apply, Finset.sum_eq_single (ι i)]
  · simp [write_apply]
  · intro x _ hx
    simp [write_apply, Ne.symm hx]
  · simp

omit [DecidableEq X] in
/-- A coordinate subspace on which the two routes have disjoint images
is recovered exactly with the route hidden. -/
theorem exact_of_disjoint_restriction (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective (kept r)) (ι : I → X) (hι : Function.Injective ι)
    (hd : Disjoint (Set.range (kept false ∘ ι)) (Set.range (kept true ∘ ι)))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact kept a (fun _ : Unit ↦ write ι) decode := by
  classical
  let V (r : Bool) := write (kept r ∘ ι)
  refine exact_of_orthogonal_images kept (write ι) V id ?_ (fun r ↦ (write_comp (kept r) ι).symm)
    a ha
  intro r s
  have hself (t : Bool) : (V t)ᴴ * V t = 1 := write_gram _ ((hk t).comp hι)
  have hcross : (V false)ᴴ * V true = 0 := by
    ext i j
    change overlap (fun t ↦ kept t ∘ ι) i j = 0
    rw [overlap_apply]
    have hne : kept false (ι i) ≠ kept true (ι j) := fun he ↦
      Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, he.symm⟩
    simpa [Function.comp_def] using hne
  have hcross' : (V true)ᴴ * V false = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hcross
  cases r <;> cases s <;> simp [hself, hcross, hcross']

omit [DecidableEq X] in
/-- If both packed routes agree on an isometric encoding, their common
image supports a trace-preserving exact decoder. -/
theorem exact_of_same_image (kept : Bool → X → Y) (hk : Function.Injective (kept false))
    (A : Matrix X I ℂ) (hA : Aᴴ * A = 1)
    (hagree : write (kept true) * A = write (kept false) * A)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Unit ⊕ Y → Matrix I Y ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact kept a (fun _ : Unit ↦ A) decode := by
  classical
  let V (_ : Unit) := write (kept false) * A
  refine exact_of_orthogonal_images kept A V (fun _ ↦ ()) ?_ ?_ a ha
  · rintro ⟨⟩ ⟨⟩
    simp only [V, eq_self, ite_true, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc ((write (kept false))ᴴ),
      write_gram _ hk, Matrix.one_mul, hA]
  · intro r
    cases r
    · rfl
    · exact hagree

/-- A supplied route flag makes the two images disjoint, so the full
cell admits the identity encoding regardless of their packed overlap. -/
theorem exact_of_supplied_route [Nonempty X] (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective (kept r)) (a : Bool → ℂ)
    (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Bool ⊕ (Bool × Y) → Matrix X (Bool × Y) ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
        Exact (fun r x ↦ (r, kept r x)) a (fun _ : Unit ↦ 1) decode := by
  classical
  let tagged (r : Bool) (x : X) := (r, kept r x)
  have hinj (r : Bool) : Function.Injective (tagged r) := fun _ _ h ↦ hk r (congrArg Prod.snd h)
  have hdisj : Disjoint (Set.range (tagged false ∘ id)) (Set.range (tagged true ∘ id)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Bool.false_ne_true (congrArg Prod.fst hy).symm
  have hid : write (id : X → X) = 1 := by
    ext x y
    simp [write_apply, Matrix.one_apply, eq_comm]
  simpa only [hid] using
    exact_of_disjoint_restriction tagged hinj id Function.injective_id hdisj a ha

end

end TDCSG.Physics.RouteOverlap
