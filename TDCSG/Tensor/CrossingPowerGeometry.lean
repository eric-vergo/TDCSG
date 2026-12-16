/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.CrossingPowerRecovery
public import TDCSG.Tensor.OrbitCrossingControl

/-!
# Plane cuts on the replicated orbit register
-/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower

open Laminar (Recovery)

noncomputable section

/-- Copy labels record independent registers at the same four physical positions. -/
def replicateSites (n : ℕ) (z : Site → ℂ) (p : Fin n × Site) : ℂ := z p.2

/-- Collect the registers at each physical site into one local alphabet. -/
def bundle {n : ℕ} (T : (Fin n × Site → Bool) → ℂ) (x : Site → Word n) : ℂ :=
  T (fun p ↦ x p.2 p.1)

private def bundleSide (n : ℕ) (U : Set Site) :
    (copyCut (fun _ : Fin n ↦ U) → Bool) ≃ (U → Word n) where
  toFun x p i := x ⟨(i, p.1), p.2⟩
  invFun x p := x ⟨p.1.2, p.2⟩ p.1.1
  left_inv _ := rfl
  right_inv _ := rfl

private def bundleSideCompl (n : ℕ) (U : Set Site) :
    (↥(copyCut (fun _ : Fin n ↦ U))ᶜ → Bool) ≃ (↥Uᶜ → Word n) where
  toFun x p i := x ⟨(i, p.1), p.2⟩
  invFun x p := x ⟨p.1.2, p.2⟩ p.1.1
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- Bundling leaves the physical flattening rank unchanged. -/
theorem rank_bundle {n : ℕ} (T : (Fin n × Site → Bool) → ℂ) (U : Set Site) :
    (flatten (bundle T) U).rank =
      Laminar.CrossingExample.reading T (copyCut (fun _ : Fin n ↦ U)) := by
  let : DecidableEq (Fin n × Site) := fun x y ↦ Classical.propDecidable (x = y)
  have h : (flatten (bundle T) U).submatrix (bundleSide n U) (bundleSideCompl n U) =
      flatten T (copyCut (fun _ : Fin n ↦ U)) := by
    ext x y
    change T (fun p ↦ merge (D := fun _ ↦ Word n) U
        (bundleSide n U x) (bundleSideCompl n U y) p.2 p.1) =
      T (merge (copyCut (fun _ ↦ U)) x y)
    apply congrArg T
    funext ⟨i, p⟩
    by_cases hp : p ∈ U
    · have hp' : (i, p) ∈ copyCut (fun _ : Fin n ↦ U) := hp
      simp [merge, hp, hp', bundleSide]
    · have hp' : (i, p) ∉ copyCut (fun _ : Fin n ↦ U) := hp
      simp [merge, hp, hp', bundleSideCompl]
  unfold Laminar.CrossingExample.reading
  exact (Matrix.rank_submatrix (flatten (bundle T) U) (bundleSide n U)
    (bundleSideCompl n U)).symm.trans (congrArg Matrix.rank h)

/-- The two realized affine cuts act on every register at a site. -/
theorem above_replicateSites {R : Setoid ℂ} {z : Site → ℂ} {a h : Bool → ℝ}
    (H : OrbitCrossing.Realization R z a h) (n : ℕ) (c : Bool) :
    above (replicateSites n z) (a c) (h c) = repeatedCut n c := by
  ext p
  change p.2 ∈ above z (a c) (h c) ↔ p.2 ∈ Laminar.CrossingExample.cut c
  rw [H.cuts]

/-- A mask from the two-cut menu is an affine plane cut exactly when its word is constant. -/
theorem mask_plane_iff {R : Setoid ℂ} {z : Site → ℂ} {a h : Bool → ℝ}
    (H : OrbitCrossing.Realization R z a h) {n : ℕ} (v : Word n) :
    (∃ t s, above (replicateSites n z) t s = mask v) ↔ ∃ c, v = fun _ ↦ c := by
  constructor
  · rintro ⟨t, s, hm⟩
    have he (i : Fin n) : (i, (true, false)) ∈ mask v ↔ v i = false := by
      cases hv : v i <;> simp [mask, copyCut, Laminar.CrossingExample.cut, hv]
    have hc (i j : Fin n) : v i = v j := by
      have e : (i, (true, false)) ∈ mask v ↔ (j, (true, false)) ∈ mask v := by
        rw [← hm]
        rfl
      rw [he, he] at e
      cases hi : v i <;> cases hj : v j <;> simp_all
    rcases n with _ | n
    · refine ⟨false, funext fun i ↦ i.elim0⟩
    · exact ⟨v 0, funext fun i ↦ hc i 0⟩
  · rintro ⟨c, rfl⟩
    exact ⟨a c, h c, above_replicateSites H n c⟩

/-- The parity law holds for the two realized plane cuts of the replicated orbit tensor. -/
theorem plane_recovery_iff {R : Setoid ℂ} {z : Site → ℂ} {a h : Bool → ℝ}
    (H : OrbitCrossing.Realization R z a h) (n : ℕ) (ρ : ℝ) :
    Recovery (tensorProduct (fun _ : Fin n ↦ bits R z)) term
      (fun c ↦ above (replicateSites n z) (a c) (h c)) ρ ↔
        ρ ≤ if n % 2 = 0 then 1 else 1 / 2 := by
  simpa only [target, H.tensor_eq, above_replicateSites H] using repeated_recovery_iff n ρ

end

end TDCSG.Tensor.CrossingPower
