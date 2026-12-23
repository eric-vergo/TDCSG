/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open TDCSG.CriticalRadius.Sturmian TDCSG.Tensor.CrossingPower
open TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid TDCSG.Walls.SwitchTable

namespace ArcDeletionReview

private def taps : Fin 3 → Fin 7 := ![0, 2, 5]

private def hexagon : Fin (2 * 3) → Word 3 :=
  ![![false, true, false], ![false, false, false], ![false, false, true],
    ![true, false, true], ![true, true, true], ![true, true, false]]

private def mask : Word 3 := fun _ ↦ false

/-- At the same rational boundary one column enters its true arc and another leaves. -/
theorem grid_tie :
    bit (3 / 7 : ℝ) (3 / 7) 0 = false ∧ bit (3 / 7 : ℝ) (3 / 7) 1 = true ∧
    bit (3 / 7 : ℝ) (4 / 7) 0 = true ∧ bit (3 / 7 : ℝ) (4 / 7) 1 = false := by
  have h₃ : ⌊(7 : ℝ) * (3 / 7)⌋ = (3 : ℤ) := by norm_num
  have h₄ : ⌊(7 : ℝ) * (4 / 7)⌋ = (4 : ℤ) := by norm_num
  exact ⟨bit_eq_gridBit (p := 3) (by decide) h₃ 0,
    bit_eq_gridBit (p := 3) (by decide) h₃ 1,
    bit_eq_gridBit (p := 3) (by decide) h₄ 0,
    bit_eq_gridBit (p := 3) (by decide) h₄ 1⟩

private theorem hexagon_reads : GridReads hexagon 3 7 (fun j ↦ (taps j).val) := by
  unfold GridReads
  decide

set_option maxRecDepth 4096 in
/-- The route from residues to actual phases can wrap around the period. -/
theorem hexagon_span :
    (∃ tap, SpanLE tap 4 ∧ ReadsAt hexagon (3 / 7 : ℝ) tap) ∧
      ¬ ∃ tap, SpanLE tap 3 ∧ ReadsAt hexagon (3 / 7 : ℝ) tap := by
  change (∃ tap, SpanLE tap 4 ∧ ReadsAt hexagon (((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) tap) ∧
      ¬ ∃ tap, SpanLE tap 3 ∧ ReadsAt hexagon (((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) tap
  constructor
  · apply (span_iff_largestGap (m := 3) (p := 3) (q := 7) (by decide) (by decide)).mpr
    exact ⟨taps, hexagon_reads, by decide⟩
  · rw [span_iff (m := 3) (p := 3) (q := 7) (by decide) (by decide)]
    unfold GridReads
    decide

private def sectors : Fin (2 * 3) → ℕ := ![0, 1, 3, 4, 5, 6]

/-- Increasing phases realize the cyclic enumeration at these same taps. -/
theorem hexagon_order : Ordered hexagon (3 / 7 : ℝ) := by
  let phase (i : Fin (2 * 3)) : ℝ := (sectors i + 1 / 2 : ℝ) / 7
  have hs : StrictMono sectors := by
    intro i j hij
    exact (show ∀ i j : Fin 6, i < j → sectors i < sectors j by decide) i j hij
  have hu : ∀ i, sectors i < 7 := by decide
  refine ⟨fun j ↦ (taps j).val, phase, ?_, ?_, fun i j ↦ ?_⟩
  · intro i j hij
    have h : (sectors i : ℝ) < sectors j := by exact_mod_cast hs hij
    dsimp [phase]
    linarith
  · intro i
    have hl : (0 : ℝ) ≤ sectors i := Nat.cast_nonneg _
    have h : (sectors i : ℝ) ≤ 6 := by exact_mod_cast (Nat.lt_succ_iff.mp (hu i))
    exact ⟨by dsimp [phase]; linarith, by dsimp [phase]; linarith⟩
  · have hf : ⌊(7 : ℝ) * phase i⌋ = (sectors i : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      dsimp [phase]
      constructor <;> linarith
    exact (bit_eq_gridBit (p := 3) (by decide) hf _).trans
      ((show ∀ i j, gridBit 3 7 (sectors i) (taps j).val = hexagon i j by decide) i j)

private def scrambled : Fin (2 * 3) → Word 3 := hexagon ∘ Equiv.swap 1 2

/-- A fixed enumeration can fail even though every row is obtained at the same taps. -/
theorem scrambled_order :
    ReadsAt scrambled (3 / 7 : ℝ) (fun j ↦ (taps j).val) ∧
      ¬ Ordered (masked scrambled mask) (3 / 7 : ℝ) := by
  change ReadsAt scrambled (((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) (fun j ↦ (taps j).val) ∧
      ¬ Ordered (masked scrambled mask) (((3 : ℕ) : ℝ) / ((7 : ℕ) : ℝ))
  constructor
  · exact (readsAt_iff_gridReads (p := 3) (q := 7) (by decide)).mpr
      (fun i ↦ hexagon_reads (Equiv.swap 1 2 i))
  · have hi : Function.Injective scrambled := fun i j h ↦ by
      have hd : ∀ a b, (∀ k, scrambled a k = scrambled b k) → a = b := by decide
      exact hd i j (congrFun h)
    rw [ordered_iff (p := 3) (q := 7) (by decide) (by decide) (by decide) (by decide) hi]
    rintro ⟨_, e, he⟩
    have h₁ : e (1, true) = 0 := (he 0 1 true).mpr (by decide)
    have h₂ : e (2, false) = 0 := (he 0 2 false).mpr (by decide)
    have h := congrArg Prod.fst (e.injective (h₁.trans h₂.symm))
    exact (by decide : (1 : Fin 3) ≠ 2) h

private def square : Fin (2 * 2) → Word 2 :=
  ![![false, false], ![false, true], ![true, true], ![true, false]]

/-- Positive masses at a nonreduced denominator can give a false positive. -/
theorem unreduced_mass :
    AtMass square 2 4 ∧ ¬ ∃ tap, ReadsAt square (2 / 4 : ℝ) tap := by
  refine ⟨⟨fun _ ↦ 1, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨tap, ht⟩
  have h := (readsAt_mod_taps (p := 2) (q := 4) (by decide)).mpr ht
  have he : ∀ s : Fin 2 → Fin 4, ¬ GridReads square 2 4 (fun j ↦ (s j).val) := by
    unfold GridReads
    decide
  exact he (fun j ↦ ⟨tap j % 4, Nat.mod_lt _ (by decide)⟩)
    ((readsAt_iff_gridReads (p := 2) (q := 4) (by decide)).mp h)

open TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim
open TDCSG.Smoothing.Horseshoe.Rim.Deletion

private theorem letter_shift (p : Itinerary) (i : ℕ) :
    letter largeStay (shift^[2] p) i = letter largeStay p (i + 1) := by
  unfold letter
  simp only [upper, shift_apply, mark_shift]
  have h₀ : (↑(2 * i) : ℤ) + ↑(2 : ℕ) = ↑(2 * (i + 1)) := by omega
  have h₁ : (↑(2 * i) : ℤ) - 1 + ↑(2 : ℕ) = ↑(2 * (i + 1)) - 1 := by omega
  rw [h₀, h₁]

/-- Different hidden positions can be essential even on actual physical orbits. -/
theorem independent_deletions (h ε : ℝ) (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) :
    ∃ x ∈ layer h, ∃ y ∈ layer h,
      (∀ k : Fin 2, dist ((word 1 1 h)^[((0 : Fin 3).succAbove k).val] x)
        ((word 1 1 h)^[((2 : Fin 3).succAbove k).val] y) ≤ ε) ∧
      ∀ i : Fin 3, ∃ k : Fin 2, ε <
        dist ((word 1 1 h)^[(i.succAbove k).val] x)
          ((word 1 1 h)^[(i.succAbove k).val] y) := by
  let marks (j : ℤ) : Option Bool := if j = 2 then some false else some true
  obtain ⟨p, -, hp⟩ := exists_mark (s := 1) (by norm_num) marks
  let q := shift^[2] p
  obtain ⟨e, hc⟩ := calibrated_intermediate hh hs hl hu (n := 1) (by decide)
  have h₀ : letter largeStay p 0 ≠ letter largeStay q 0 := by
    intro he
    have he' := congrArg (fun a : Letter Bool ↦ a.2.2) (he.trans (letter_shift p 0))
    simp [letter, hp, marks, largeStay] at he'
  have h₁ : letter largeStay p 1 ≠ letter largeStay q 1 := by
    intro he
    have he' := congrArg (fun a : Letter Bool ↦ a.2.2) (he.trans (letter_shift p 1))
    simp [letter, hp, marks, largeStay] at he'
  refine ⟨e p, (e p).property, e q, (e q).property, ?_, ?_⟩
  · intro k
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with rfl | rfl
    · exact (hc p q 1 0).mpr (letter_shift p 0).symm
    · exact (hc p q 2 1).mpr (letter_shift p 1).symm
  · intro i
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl
    · exact ⟨0, lt_of_not_ge fun h ↦ h₁ ((hc p q 1 1).mp h)⟩
    · exact ⟨0, lt_of_not_ge fun h ↦ h₀ ((hc p q 0 0).mp h)⟩
    · exact ⟨0, lt_of_not_ge fun h ↦ h₀ ((hc p q 0 0).mp h)⟩

/-- When nothing survives, the real layer can carry at most one message. -/
theorem empty_survivor (h ε : ℝ) (n : ℕ) (A : Finset ℂ)
    (ha : Separated h ε n 0 A) : A.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  obtain ⟨k, -⟩ := ha.2 hx hy hne 0 0
  exact Fin.elim0 k

private theorem middle_bounds_at_two (ε : ℝ) (hb : Bounds (1 / 20000) ε 2 2 8 7 19) :
    (∃ A, Separated (1 / 20000) ε 2 2 A ∧ 17 ≤ A.card) ∧
      ∀ A, Separated (1 / 20000) ε 2 2 A → A.card ≤ 144 := by
  obtain ⟨⟨A, hA, hcard⟩, hup⟩ := hb
  refine ⟨⟨A, hA, ?_⟩, fun B hB ↦ ?_⟩
  · norm_num at hcard
    omega
  · have h := hup B hB
    norm_num at h
    omega

/-- Both closed calibration endpoints give a nontrivial code and a packing cap. -/
theorem intermediate_endpoints (ε : ℝ)
    (he : ε = 73 / 2000000 ∨ ε = 76 / 2000000) :
    (∃ A, Separated (1 / 20000) ε 2 2 A ∧ 17 ≤ A.card) ∧
      ∀ A, Separated (1 / 20000) ε 2 2 A → A.card ≤ 144 := by
  have hl : 73 * (1 / 20000 : ℝ) / 100 ≤ ε := by rcases he with rfl | rfl <;> norm_num
  have hu : ε ≤ 76 * (1 / 20000 : ℝ) / 100 := by rcases he with rfl | rfl <;> norm_num
  exact middle_bounds_at_two _ (intermediate_bounds (by norm_num) (by norm_num) hl hu (by decide) 2)

/-- A tolerance strictly inside the fine regime gives different concrete bounds. -/
theorem fine_interior :
    (∃ A, Separated (1 / 20000) (1 / 200000) 2 2 A ∧ 27 ≤ A.card) ∧
      ∀ A, Separated (1 / 20000) (1 / 200000) 2 2 A → A.card ≤ 524 := by
  obtain ⟨⟨A, hA, hcard⟩, hup⟩ :=
    fine_bounds (h := 1 / 20000) (ε := 1 / 200000) (n := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 2
  refine ⟨⟨A, hA, ?_⟩, fun B hB ↦ ?_⟩
  · norm_num at hcard
    omega
  · have h := hup B hB
    norm_num at h
    omega

private def symbols : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (by simp)

/-- Each residue can agree on confusable words while the other separates them. -/
theorem checksum_projections :
    let x : List (Fin 3) := [0, 1]
    let y : List (Fin 3) := [1, 0]
    let z : List (Fin 3) := [0, 2]
    Collision x y ∧
      (checksum symbols 1 x).1 = (checksum symbols 1 y).1 ∧
      (checksum symbols 1 x).2 ≠ (checksum symbols 1 y).2 ∧
    Collision x z ∧
      (checksum symbols 1 x).2 = (checksum symbols 1 z).2 ∧
      (checksum symbols 1 x).1 ≠ (checksum symbols 1 z).1 := by
  dsimp only
  exact ⟨⟨0, by decide, 1, by decide, rfl⟩, by decide, by decide,
    ⟨1, by decide, 1, by decide, rfl⟩, by decide, by decide⟩

/-- A checksum indexed by the wrong intact length can fail on a single loss. -/
theorem checksum_wrong_length :
    let x : List (Fin 3) := [0, 1]
    let y : List (Fin 3) := [1, 0]
    checksum symbols 0 x = checksum symbols 0 y ∧ Collision x y ∧ x ≠ y := by
  dsimp only
  exact ⟨by decide, ⟨0, by decide, 1, by decide, rfl⟩, by decide⟩

/-- Even at the intended intact length a checksum class can collide after two losses. -/
theorem checksum_two_losses :
    let x : List (Fin 3) := [0, 0, 0]
    let y : List (Fin 3) := [0, 1, 2]
    checksum symbols 2 x = checksum symbols 2 y ∧
      ¬ Collision x y ∧ (x.eraseIdx 1).eraseIdx 1 = (y.eraseIdx 1).eraseIdx 1 := by
  dsimp only
  have he : checksum symbols 2 [0, 0, 0] = checksum symbols 2 [0, 1, 2] := by decide
  exact ⟨he, fun hc ↦ (by decide : ([0, 0, 0] : List (Fin 3)) ≠ [0, 1, 2])
    (checksum_unique symbols rfl rfl he hc), rfl⟩

#print axioms bit_eq_gridBit
#print axioms AtMass.witnesses
#print axioms TDCSG.Tiling.ArcGrid.ordered_iff
#print axioms TDCSG.Tiling.ArcGrid.unordered_iff
#print axioms ordered_installed_iff
#print axioms TDCSG.Tiling.ArcGrid.sensor_iff
#print axioms TDCSG.Tiling.ArcGrid.menu_iff
#print axioms span_iff_largestGap
#print axioms square_span_iff
#print axioms Calibrated.collision_iff
#print axioms Calibrated.separated_iff
#print axioms Calibrated.extract
#print axioms Calibrated.upper
#print axioms checksum_unique
#print axioms intermediate_bounds
#print axioms fine_bounds
#print axioms grid_tie
#print axioms hexagon_span
#print axioms hexagon_order
#print axioms scrambled_order
#print axioms unreduced_mass
#print axioms independent_deletions
#print axioms empty_survivor
#print axioms intermediate_endpoints
#print axioms fine_interior
#print axioms checksum_projections
#print axioms checksum_wrong_length
#print axioms checksum_two_losses

end ArcDeletionReview
