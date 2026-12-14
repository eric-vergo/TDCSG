/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TDCSG.Physics.SpinTransport
public import TDCSG.Walls.SpinKLBasic
public import TDCSG.Family.ShiftWord

/-!
# Literal disk words on the first moving-frame line

The unitary representation on the site register is the existing one for lifted
permutations. A literal word supplies its lift, including inactive and inverse
letters.
-/

@[expose] public noncomputable section

open Complex Equiv Matrix Set
open scoped InnerProductSpace ComplexConjugate
open TDCSG.Family TDCSG.Physics TDCSG.CriticalRadius.IntervalWalk
  TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.SpinSelector

variable {n : ℕ} {r : ℝ} {z : ℂ}

/-- The positively lifted turn in one of the two disks. -/
def generator (c : ({leftCenter, rightCenter} : Set ℂ)) : spinLiftGroup n r :=
  ⟨spinLiftGenerator n r c, Subgroup.subset_closure (by
    rcases c.property with h | h
    · rw [h]
      simp
    · rw [h]
      simp)⟩

/-- Use the positive lift for a forward letter and its inverse for a backward letter. -/
def letterLift (n : ℕ) (r : ℝ) : Letter → spinLiftGroup n r
  | .a => generator ⟨leftCenter, by simp⟩
  | .aInv => (generator ⟨leftCenter, by simp⟩)⁻¹
  | .b => generator ⟨rightCenter, by simp⟩
  | .bInv => (generator ⟨rightCenter, by simp⟩)⁻¹

/-- Pair the planar and spin actions of the literal word, with its head applied first. -/
def wordLift (n : ℕ) (r : ℝ) : List Letter → spinLiftGroup n r
  | [] => 1
  | l :: w => wordLift n r w * letterLift n r l

theorem wordLift_fst (hr : 0 ≤ r) (w : List Letter) (z : ℂ) :
    (wordLift n r w).val.1 z = applyWord n r w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [wordLift, Subgroup.coe_mul, Prod.fst_mul, Perm.mul_apply, ih, applyWord]
    suffices (letterLift n r l).val.1 = l.perm n r by rw [this]
    cases l <;> simp [letterLift, generator, spinLiftGenerator, spinPerm_encode _ _ hr,
      Letter.perm, permA, permB]

theorem wordLift_snd (w : List Letter) : (wordLift n r w).val.2 = bundleWord n r w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordLift, Subgroup.coe_mul, Prod.snd_mul, bundleWord, ih]
    congr 1
    cases l <;> simp [letterLift, generator, spinLiftGenerator, bundleLetter, turn, Letter.center]

theorem wordLift_append (u v : List Letter) :
    wordLift n r (u ++ v) = wordLift n r v * wordLift n r u := by
  induction u with
  | nil => simp [wordLift]
  | cons l u ih => simp [wordLift, ih, mul_assoc]

theorem wordLift_reverse (w : List Letter) :
    wordLift n r (w.reverse.map inverseLetter) = (wordLift n r w)⁻¹ := by
  induction w with
  | nil => simp [wordLift]
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, wordLift_append, ih]
    cases l <;> simp [wordLift, inverseLetter, letterLift]

/-- Every lift of the two-disk group can be implemented by a literal rotation word. -/
theorem wordLift_surjective (n : ℕ) (r : ℝ) : Function.Surjective (wordLift n r) := by
  intro G
  suffices ∃ w, (wordLift n r w).val = G.val by
    obtain ⟨w, hw⟩ := this
    exact ⟨w, Subtype.ext hw⟩
  refine Subgroup.closure_induction (p := fun F _ ↦ ∃ w, (wordLift n r w).val = F)
    ?_ ⟨[], rfl⟩ ?_ ?_ G.property
  · rintro F (h | h)
    · exact ⟨[.a], by simpa [wordLift, letterLift, generator] using h.symm⟩
    · exact ⟨[.b], by simpa [wordLift, letterLift, generator] using h.symm⟩
  · rintro F H _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨v ++ u, by rw [wordLift_append, Subgroup.coe_mul]⟩
  · rintro F _ ⟨w, rfl⟩
    exact ⟨w.reverse.map inverseLetter, by rw [wordLift_reverse, Subgroup.coe_inv]⟩

/-- The first-line phase of the literal word at a site. -/
def pathPhase (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) : ℂ :=
  spinLiftPhase (wordLift n r w).val z

/-- The full spinor uses its own affine frame at each endpoint. -/
theorem word_apply_frame (hn : n ≠ 0) (hr : 0 < r) (w : List Letter) (z : ℂ) (v : SpinFiber) :
    liftedWord n r w z *ᵥ (affineFrame z *ᵥ v) =
      affineFrame (applyWord n r w z) *ᵥ
        (diagonal ![pathPhase n r w z, conj (pathPhase n r w z)] *ᵥ v) := by
  have h := spinLift_apply_affineFrame hn hr (wordLift n r w).property z v
  rw [wordLift_snd, wordLift_fst hr.le, bundleWord_apply hr.le] at h
  exact congrArg Prod.snd h

theorem pathPhase_of_valid (hr : 0 < r) {w : List Letter} (hw : WordValid n r w z z) :
    pathPhase n r w z = Family.phase (encode n r) ^ turns w := by
  have h := liftedWord_frame hr hw
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  rw [pathPhase, spinLiftPhase, wordLift_snd, bundleWord_apply hr.le]
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, affineFrame, rotor,
    spinPhaseMatrix] using h'

theorem norm_pathPhase (hn : n ≠ 0) (hr : 0 < r) (w : List Letter) (z : ℂ) :
    ‖pathPhase n r w z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (spinLiftPhase_pow hn hr (wordLift n r w).property z) (Nat.mul_ne_zero two_ne_zero hn)

/-- A literal word gives a unitary of the counting-measure site register. -/
def transport (hn : n ≠ 0) (hr : 0 < r) (w : List Letter) : SpinKL.Site ≃ₗᵢ[ℂ] SpinKL.Site :=
  SpinKL.error hn hr (wordLift n r w)

/-- The two word transports on orthogonal coherent path flags. -/
def controlledTransport (hn : n ≠ 0) (hr : 0 < r) (u v : List Letter) :
    WithLp 2 (SpinKL.Site × SpinKL.Site) ≃ₗᵢ[ℂ] WithLp 2 (SpinKL.Site × SpinKL.Site) :=
  (transport hn hr u).withLpProdCongr 2 (transport hn hr v)

theorem controlledTransport_apply (hn : n ≠ 0) (hr : 0 < r) (u v : List Letter)
    (X Y : SpinKL.Site) :
    controlledTransport hn hr u v (WithLp.toLp 2 (X, Y)) =
      WithLp.toLp 2 (transport hn hr u X, transport hn hr v Y) := rfl

theorem transport_ket (hn : n ≠ 0) (hr : 0 < r) (w : List Letter) (z : ℂ) :
    transport hn hr w (ket z) = pathPhase n r w z • ket (applyWord n r w z) := by
  simpa only [transport, pathPhase, wordLift_fst hr.le] using
    SpinKL.error_ket hn hr (wordLift n r w) z

theorem inner_transport (hn : n ≠ 0) (hr : 0 < r) (u v : List Letter) (z : ℂ) :
    ⟪transport hn hr u (ket z), transport hn hr v (ket z)⟫_ℂ =
      if applyWord n r u z = applyWord n r v z then
        conj (pathPhase n r u z) * pathPhase n r v z else 0 := by
  rw [transport_ket, transport_ket, inner_smul_left, inner_smul_right, inner_ket]
  split <;> simp

end TDCSG.SpinSelector
