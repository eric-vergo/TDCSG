/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of the three finite observation menus -/

noncomputable section

namespace MenuReview

namespace Rows

open Polynomial TDCSG.Continuation.Mahler.Poles.Stride Phase.Relative.RowDistance

variable {K : Type*} [Field K] [Algebra K ℂ] {a h D e f g : ℕ} {M : Finset Row}

/-- Known deletions and asymmetric budgets of adversarial replacements on the survivors. -/
def Unique (K : Type*) [Field K] [Algebra K ℂ] (a h D : ℕ) (M : Finset Row) (g e f : ℕ) :
    Prop :=
  ∀ T ⊆ M, (M \ T).card ≤ g → ∀ (p q : K[X]) (y : Record a h D), Valid D p → Valid D q →
    rowDistance T (record a h D (mapped p)) y ≤ e →
    rowDistance T (record a h D (mapped q)) y ≤ f →
    totals (a ^ h) (mapped p) = totals (a ^ h) (mapped q)

theorem puncture (x y : Record a h D) :
    (∃ T ⊆ M, (M \ T).card ≤ g ∧ rowDistance T x y ≤ e) ↔ rowDistance M x y ≤ g + e := by
  classical
  let A := M.filter fun s ↦ x s ≠ y s
  constructor
  · rintro ⟨T, -, hg, he⟩
    have hu : A ⊆ M \ T ∪ T.filter fun s ↦ x s ≠ y s := by
      intro s hs
      obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hs
      by_cases ht : s ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, ht⟩)
    exact (Finset.card_le_card hu).trans <|
      (Finset.card_union_le _ _).trans (Nat.add_le_add hg he)
  · intro hd
    change A.card ≤ g + e at hd
    obtain ⟨S, hs, hc⟩ := Finset.exists_subset_card_eq (min_le_right g A.card)
    refine ⟨M \ S, Finset.sdiff_subset, ?_, ?_⟩
    · have h : M \ (M \ S) ⊆ S := by
        intro s ht
        simp only [Finset.mem_sdiff] at ht
        tauto
      exact (Finset.card_le_card h).trans (hc.trans_le (min_le_left _ _))
    · have h : ((M \ S).filter fun s ↦ x s ≠ y s) = A \ S := by
        ext s
        simp [A, and_right_comm]
      rw [rowDistance, h, Finset.card_sdiff_of_subset hs, hc]
      omega

theorem mixed_iff (ha : 2 ≤ a) (hh : 0 < h) (hD : 1 ≤ D)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    Unique K a h D M g e f ↔ g + (e + f) < distance K a h D M := by
  constructor
  · intro h
    by_contra! hle
    obtain ⟨p, hp, -, hn, he⟩ := exists_at_distance (K := K) ha hh hD hd
    obtain ⟨T, hT, hg, hr⟩ := (puncture _ _).mpr (he.trans_le hle)
    obtain ⟨y, hy, hy'⟩ := (exists_received_iff _ _).mpr hr
    exact hn (by simpa using h T hT hg p 0 y hp (by simp [Valid]) hy (by simpa using hy'))
  · intro h T hT hg p q y hp hq hy hy'
    by_contra hn
    have hu := (exists_received_iff _ _).mp ⟨y, hy, hy'⟩
    exact h.not_ge ((distance_le ha hh hd hp hq hn).trans
      ((puncture _ _).mp ⟨T, hT, hg, hu⟩))

open Base512

theorem one_of_each :
    Unique E 2 9 7 menu 1 1 1 ∧ ¬ Unique E 2 9 8 menu 1 1 1 := by
  rw [mixed_iff (by decide) (by decide) (by decide) good_menu,
    mixed_iff (by decide) (by decide) (by decide) good_menu, distances.1, distances.2]
  decide

section

set_option linter.hashCommand false

#print axioms puncture
#print axioms mixed_iff
#print axioms one_of_each
#print axioms erasure_iff
#print axioms corruption_iff
#print axioms record_eq_of_totals_eq
#print axioms exists_at_distance
#print axioms erasure_control
#print axioms distances

end

end Rows

namespace Cuts

open TDCSG.Tensor CrossingPower CutSynthesis
open Laminar.CrossingExample (reading)

variable {m : ℕ}

theorem prescribed (w : Word m) :
    ∃ (z : Fin m × Site → ℂ) (p : Admissible z),
      reading (term w) (physical z p) = 1 ∧ reading (target m) (physical z p) = 4 ^ m := by
  classical
  let b : Word m := fun _ ↦ false
  let z : Fin m × Site → ℂ := fun x ↦ if x ∈ oriented w b then 1 else 0
  have h : above z 0 0 = oriented w b := by
    ext x
    by_cases hx : x ∈ oriented w b <;> simp [above, proj, z, hx]
  refine ⟨z, ⟨(0, 0), w, b, h⟩, ?_⟩
  change reading (term w) (above z 0 0) = 1 ∧ reading (target m) (above z 0 0) = 4 ^ m
  rw [h, (ranks w b).1, (ranks w b).2]
  simp [mismatches]

theorem collapsed (hm : 0 < m) :
    IsEmpty (Admissible (fun _ : Fin m × Site ↦ (0 : ℂ))) := by
  constructor
  rintro ⟨⟨θ, t⟩, v, b, h⟩
  let j : Fin m := ⟨0, hm⟩
  have f (c : Bool) : t < proj θ 0 ↔ c = b j := by
    change (j, false, c) ∈ above (fun _ ↦ (0 : ℂ)) θ t ↔ _
    rw [h, mem_oriented]
    simp
  exact (Bool.not_eq_self _).mp ((f (!(b j))).mp ((f (b j)).mpr rfl))

theorem sharp :
    (∀ z : Fin 7 × Site → ℂ, Laminar.Recovery (target 7) term (physical z) (1 / 2)) ∧
    ¬ (∀ z : Fin 8 × Site → ℂ, Laminar.Recovery (target 8) term (physical z) (1 / 2)) ∧
    ¬ (∃ w : Word 7, ∀ (z : Fin 7 × Site → ℂ) (p : Admissible z),
        2 ≤ reading (term w) (physical z p)) := by
  rw [universal_recovery_iff (by decide), universal_recovery_iff (by decide)]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨z, p, h, -⟩ := prescribed w
  exact absurd ((hw z p).trans_eq h) (by decide)

section

set_option linter.hashCommand false

#print axioms prescribed
#print axioms collapsed
#print axioms sharp
#print axioms exists_covering_walk
#print axioms card_realizable_le
#print axioms improvement_iff
#print axioms exists_sharp_orbit
#print axioms universal_rank_floor_iff
#print axioms universal_raw_iff
#print axioms universal_recovery_iff

end

end Cuts

namespace Code

open scoped Matrix
open TDCSG.Tiling Distance PatternCapacity PatternRigidity

theorem ten (z : Fin 5 → ℂ) (hz : ∀ i, ‖z i‖ = 1) (U : Matrix (Fin 5) (Fin 5) ℂ)
    (hU : Uᴴ * U = 1) :
    let V := mix (cat (m := 10) 1 z) U
    IsCode V ∧ (∀ t, amplitudes V t ≠ 0 ↔ t.val % 2 = 1) ∧
      ∀ s, Recoverable V s ↔ s.card ≤ 1 := by
  intro V
  obtain ⟨hc, hs, hr⟩ := (normal_form (V := V) (by decide) (by decide)).mpr
    ⟨1, z, U, hz, hU, rfl⟩
  refine ⟨hc, ?_, recoverable_iff (by decide) (by decide) hc hs hr⟩
  obtain ⟨p, hp⟩ := parity (by decide) (by decide) hc hs hr
  have hz₀ : amplitudes V 0 = 0 := by
    have h : ∀ (i : Fin (10 / 2)) (b : Bool), cut 10 0 false ≠ pair 1 i b := by decide
    funext j
    simp [V, amplitudes, mix, cat, h]
  have hn : p.val ≠ 0 := fun he ↦ (hp 0).mpr he.symm hz₀
  rwa [show p.val = 1 by omega] at hp

theorem seam (z : Fin 5 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    let V := cat (m := 10) 1 z
    let s : Finset (Fin 10) := {9, 0}
    (∀ e i j, unitGram V s e e i i = unitGram V s e e j j) ∧
      ∃ i j, i ≠ j ∧ ∃ e f, unitGram V s e f i j ≠ 0 := by
  intro V s
  have hs : s.Nonempty := ⟨0, by decide⟩
  refine ⟨(populations_iff (p := 1) (by decide) (by decide) hs hz).mpr ?_,
    (coherence_iff (p := 1) (by decide) (by decide) hs hz).mpr ?_⟩
  · unfold OneBand
    decide
  · unfold Missing
    decide

theorem two :
    ∃ V : Fin 1 → (Fin 2 → Bool) → ℂ, IsCode V ∧ Supported V ∧ Recoverable V Finset.univ := by
  let z : Fin (2 / 2) → ℂ := fun _ ↦ 1
  have hc := cat_isCode (m := 2) 0 (z := z) (fun _ ↦ norm_one)
  refine ⟨cat (m := 2) 0 z, hc, cat_supported _ _, hc.recoverable_iff.mpr ?_⟩
  intro M
  suffices ∀ A : Fin (2 / 2) → Fin (2 / 2) → ℂ, Scalar A from this _
  have h : ∀ i : Fin (2 / 2), i = 0 := by decide
  exact fun A ↦ ⟨A 0 0, fun i j ↦ by rw [h i, h j, ite_eq_left rfl]⟩

section

set_option linter.hashCommand false

#print axioms ten
#print axioms seam
#print axioms two
#print axioms Supported.disjoint
#print axioms Supported.adjacent
#print axioms parity
#print axioms normal_form
#print axioms PatternRigidity.recoverable_iff
#print axioms installed_rigidity

end

end Code

end MenuReview
