/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutCover
public import TDCSG.Physics.ActionReadoutEight

/-!
# Joint readout of square motion and logical information

The quotient ranges from all 120 planar permutations to all 61440 projective
actions. At nine uses the projective upper bound is unconditional. Attainment
here uses the explicit minimum free-sector count as its only remaining input.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

/-- A message of the specified dimension in the given number of physical slots. -/
def Achievable (B : Erasure) (k b : ℕ) : Prop :=
  ∃ J : Fin b → Space (Slots k), Readout B J

private theorem planar_cover (w : Word) : ∃ p, Same planar w (lift p) :=
  ⟨label w, (same_planar _ _).mpr ((label_eq_iff _ _).mp (label_lift _).symm)⟩

/-- Exact planar discrimination is impossible in fewer than three slots
without ancillary space, even if only a single state must be transmitted. -/
theorem planar_impossible {k : ℕ} (hk : k ≤ 2) : ¬Achievable planar k 1 := by
  rintro ⟨J, hJ⟩
  have h := hJ.joint lift (fun _ _ he ↦ lift_injective he.1)
  exact short_impossible hk _ (Orthonormal.comp h (fun z : Planar × Unit ↦ (z.1, 0))
    (fun _ _ h ↦ Prod.ext (congrArg (Prod.fst (β := Fin 1)) h) (Subsingleton.elim _ _)))

/-- Three registers suffice for all 120 planar labels. -/
theorem planar_identification : Achievable planar 3 1 := by
  let x : Slots 3 := Fin.castLE (by decide : 3 ≤ 6)
  let J : Fin 1 → Space (Slots 3) := fun _ ↦ ket x
  have hp : Pure planar J x := by
    intro _ y hy
    have he : y = x := by
      by_contra h
      simp [J, ket, h] at hy
    subst y
    exact fun _ ↦ rfl
  exact ⟨J, hp.readout lift planar_cover (Orthonormal.comp planar_three
    (fun z : Planar × Fin 1 ↦ (z.1, ()))
    (fun _ _ h ↦ Prod.ext (congrArg (Prod.fst (β := Unit)) h) (Subsingleton.elim _ _)))⟩

/-- A six-dimensional logical system survives simultaneous readout of the
entire planar action on four registers. This uses all signed words. -/
theorem planar_six : Achievable planar 4 6 := by
  let J : Fin 6 → Space (Slots 4) := fun i ↦ ket (four i)
  have hp : Pure planar J (four 0) := by
    intro i y hy b
    have he : y = four i := by
      by_contra h
      simp [J, ket, h] at hy
    subst y
    have hg : gain (planar.word b) (four i) = gain (planar.word b) (four 0) := by
      rw [four_gain, four_gain]
    simpa only [gain, planar.counter, character] using hg
  exact ⟨J, hp.readout lift planar_cover planar_four⟩

/-- Three distinct letters make a free string. -/
theorem free_of_three {k : ℕ} {y : Slots k} (j : Fin 3 → Fin k)
    (hj : Function.Injective (y ∘ j)) : Free y := by
  obtain ⟨w, hw⟩ := three_transitive (Fin.castLE (by decide : 3 ≤ 6)) (y ∘ j)
    (Fin.castLE_injective (by decide : 3 ≤ 6)) hj
  intro p q he
  have hh : label (w ++ lift p) = label (w ++ lift q) := by
    apply Function.Embedding.ext
    intro i
    let a := Fin.castLE (by decide : 3 ≤ 6) i
    have e : dest w a = y (j i) := hw i
    change dest (w ++ lift p) a = dest (w ++ lift q) a
    rw [dest_append, dest_append, e]
    exact congrFun he (j i)
  rw [label_eq_iff, Nine.perm_append, Nine.perm_append] at hh
  exact lift_injective (mul_right_cancel hh)

/-- Full projective readout in nine slots cannot transmit a 53-level system. -/
theorem projective_cap {b : ℕ} (h : Achievable projective 9 b) : b ≤ 52 := by
  obtain ⟨_, hj⟩ := h
  simpa using Nine.upper hj

/-- Matching attainment conditional only on the finite free-sector census. -/
theorem projective_optimum
    (hc : ∀ ψ : Frequency projective, 6300 ≤ (freeSector projective Nine.origin ψ).card) :
    IsGreatest {b | Achievable projective 9 b} 52 :=
  ⟨nine_lower hc, fun _ h ↦ projective_cap h⟩

end TDCSG.Physics.ActionReadout.Square
