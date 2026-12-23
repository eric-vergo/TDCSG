/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of physical cuts and code support -/

open TDCSG TDCSG.Supercritical TDCSG.Tensor TDCSG.Tensor.CrossingPower
open TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.Laminar.CrossingExample (reading)
open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis
open TDCSG.Tiling.PatternCapacity (Supported column word)

namespace TDCSG.CutReview

variable {m : ℕ} {z : Fin m × Site → ℂ}

/-- Some admissible half-plane gives this term rank one. -/
def UnitReading (z : Fin m × Site → ℂ) (v : Word m) : Prop :=
  ∃ p : Admissible z, reading (term v) (physical z p) = 1

/-- Rank one detects precisely which partition words occur, even without a table assumption. -/
theorem unitReading_iff (v : Word m) : UnitReading z v ↔ Realizable z v := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨w, b, he⟩ := p.property
    rw [physical, he, (ranks w b).2] at h
    have hv : v = w := by
      funext j
      by_contra hj
      have hp : 0 < mismatches v w :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      exact (Nat.one_lt_pow hp.ne' (by decide : 1 < 4)).ne' h
    exact hv.symm ▸ (show Realizable z w from ⟨_, _, b, he⟩)
  · rintro ⟨θ, h, b, he⟩
    refine ⟨⟨(θ, h), v, b, he⟩, ?_⟩
    change reading (term v) (above z θ h) = 1
    rw [he, (ranks v b).2]
    simp [mismatches]

/-- Every occupied computational word labels a term attaining rank one somewhere. -/
theorem supported_iff (hz : ExactMenu z) {L : Type} (V : L → Word m → ℂ) :
    Supported V ↔ ∀ i w, V i w ≠ 0 → UnitReading z w := by
  simp only [Supported, unitReading_iff, hz _, eq_comm (a := row _)]

/-- Reversing a strict physical cut changes the observed subset but preserves all term ranks. -/
theorem duplicate_profile (hz : StableMenu z) (i : Fin (2 * m)) :
    ∃ p q : Admissible z, physical z p ≠ physical z q ∧
      reading (term (row i)) (physical z p) = 1 ∧
      ∀ w, reading (term w) (physical z p) = reading (term w) (physical z q) := by
  obtain ⟨_, _, hu, _, hs⟩ := hz
  obtain ⟨θ, h, b, hb⟩ := hs i
  have hc := hb z hu
  have hr : above z (θ + Real.pi) (-h) = oriented (row i) (fun j ↦ !b j) := by
    have he : above z (θ + Real.pi) (-h) = (oriented (row i) b)ᶜ := by
      ext p
      change -h < proj (θ + Real.pi) (z p) ↔ p ∉ oriented (row i) b
      rw [show proj (θ + Real.pi) (z p) = -proj θ (z p) by
        simp [proj, Real.cos_add_pi, Real.sin_add_pi, add_comm], neg_lt_neg_iff]
      exact ⟨fun hlt hm ↦ hlt.not_gt ((hc p).1 hm), (hc p).2⟩
    rw [he]
    ext ⟨j, a, c⟩
    simp only [Set.mem_compl_iff, mem_oriented]
    cases c <;> cases a <;> cases b j <;> cases row i j <;> decide
  refine ⟨⟨(θ, h), row i, b, hc.above_eq⟩,
    ⟨(θ + Real.pi, -h), row i, _, hr⟩, ?_⟩
  simp only [physical, hc.above_eq, hr, (ranks _ _).2]
  refine ⟨fun he ↦ ?_, by simp [mismatches], fun _ ↦ trivial⟩
  have hb' := congrArg Prod.snd (oriented_injective
    (a₁ := (row i, b)) (a₂ := (row i, fun j ↦ !b j)) he)
  let j : Fin m := ⟨0, by have := i.isLt; omega⟩
  have hne : b j = !b j := congrFun hb' j
  cases hh : b j <;> simp [hh] at hne

/-- Choosing a term after seeing the physical cut beats any one fixed term. -/
theorem seven :
    ∃ y : Fin 7 × Site → ℂ, StableMenu y ∧
      (∀ p, y p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) 0) ∧
      Nat.card {v : Word 7 // UnitReading y v} = 14 ∧
      (∀ r : ℕ, (∃ w, ∀ p, r ≤ reading (term w) (physical y p)) ↔ r ≤ 64) ∧
      ∀ p, ∃ w, reading (term w) (physical y p) = 16384 := by
  have h0 : (0 : ℂ) ∈ closedUnion (necklaceRadius 5) := by
    left
    change dist (0 : ℂ) leftCenter ≤ necklaceRadius 5
    simp only [dist_eq_norm, leftCenter, sub_neg_eq_add, zero_add, norm_one]
    linarith [two_lt_necklaceRadius_five]
  obtain ⟨y, hy, hs⟩ := exists_orbit_menu (m := 7) (by decide) 0 h0
  refine ⟨y, hs, hy, ?_⟩
  obtain ⟨_, _, hu, he, _⟩ := hs
  have hz := (he y hu).2
  refine ⟨(Nat.card_congr (Equiv.subtypeEquivRight unitReading_iff)).trans hz.card,
    fun r ↦ hz.rank_floor_iff (by decide) r, fun p ↦ ?_⟩
  obtain ⟨v, b, hv⟩ := p.property
  refine ⟨fun j ↦ !v j, ?_⟩
  rw [physical, hv, (ranks v b).2]
  have hm : mismatches (fun j ↦ !v j) v = 7 := by simp [mismatches]
  rw [hm]
  decide

/-- Losing the first block identifies two surviving words and produces a nonzero
off-diagonal entry. Losing two separated sites of the last block still permits decoding. -/
theorem five : ¬ Recoverable (column 5) {0, 1} ∧ Recoverable (column 5) {2, 4} := by
  constructor
  · intro h
    let s : Finset (Fin 5) := {0, 1}
    let x := word 5 0 false
    let y := word 5 1 false
    have he : (Distance.split s x).2 = (Distance.split s y).2 := by
      funext k
      change x k.val = y k.val
      have hk : k.val ≠ 0 ∧ k.val ≠ 1 := by simpa [s] using k.property
      simp [x, y, word, PatternCapacity.cut, show ¬ k.val.val < 2 by omega]
    obtain ⟨c, hc⟩ := detects_iff.mp h.detects (Distance.split s x).1 (Distance.split s y).1
    have hg := PatternCapacity.gram_entry (m := 5) (s := s) (by decide) 0 1 false false
    rw [ite_eq_left he, hc 0 1] at hg
    norm_num at hg
  · apply PatternCapacity.Safe.recoverable _ (by decide)
    unfold PatternCapacity.Safe
    decide

/-- The rank-one test picks the basis words of a support with logical dimension three. -/
theorem dimension {y : Fin 7 × Site → ℂ} (hy : ExactMenu y) {k : ℕ} (hk : 0 < k) :
    (∃ V : Fin k → Word 7 → ℂ, IsCode V ∧
      (∀ i w, V i w ≠ 0 → UnitReading y w) ∧ ∀ t, Recoverable V {t}) ↔ k ≤ 3 := by
  simp only [← supported_iff hy]
  exact PatternCapacity.exists_iff (by decide : 2 ≤ 7) hk

/-- One physical cut for each partition word, with arbitrary available orientations. -/
def Panel (z : Fin m × Site → ℂ) (p : Fin (2 * m) → Admissible z) : Prop :=
  ∀ i, ∃ b, physical z (p i) = oriented (row i) b

theorem exists_panel (hz : ExactMenu z) : ∃ p, Panel z p := by
  have h (i : Fin (2 * m)) : ∃ p : Admissible z, ∃ b, physical z p = oriented (row i) b := by
    obtain ⟨θ, t, b, he⟩ := (hz _).mpr ⟨i, rfl⟩
    exact ⟨⟨(θ, t), _, _, he⟩, b, he⟩
  exact Classical.axiomOfChoice h

/-- Keep multiplicities but forget the association of ranks with cuts. -/
noncomputable def histogram (z : Fin m × Site → ℂ) (p : Fin (2 * m) → Admissible z)
    (w : Word m) : Multiset ℕ :=
  Finset.univ.val.map fun i ↦ reading (term w) (physical z (p i))

/-- On any such panel the anonymous ranks cannot distinguish complementary terms. -/
theorem anonymous_ranks (hm : 0 < m) {p : Fin (2 * m) → Admissible z}
    (hp : Panel z p) (w : Word m) :
    w ≠ (fun j ↦ !w j) ∧ histogram z p w = histogram z p (fun j ↦ !w j) := by
  constructor
  · intro hw
    let j : Fin m := ⟨0, hm⟩
    have hj : w j = !w j := congrFun hw j
    cases h : w j <;> simp [h] at hj
  let f (i : Fin (2 * m)) : Fin (2 * m) :=
    ⟨if i.val < m then i.val + m else i.val - m, by split <;> omega⟩
  have hf : Function.Involutive f := by
    intro i
    apply Fin.ext
    dsimp [f]
    split_ifs <;> omega
  let e := hf.toPerm f
  have he (i : Fin (2 * m)) (j : Fin m) : row (e i) j = !row i j := by
    change row (f i) j = !row i j
    rw [Bool.eq_iff_iff, show (!row i j) = true ↔ ¬ row i j = true by cases row i j <;> decide,
      row_true, row_true]
    dsimp [f]
    split <;> omega
  have hperm := congrArg Finset.val (Finset.map_univ_equiv e)
  rw [Finset.map_val] at hperm
  unfold histogram
  conv_rhs => rw [← hperm, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  obtain ⟨b, hb⟩ := hp i
  obtain ⟨c, hc⟩ := hp (e i)
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, hb, hc, (ranks _ _).2]
  unfold mismatches
  congr 2
  apply Finset.filter_congr
  intro j _
  simp [he]

end TDCSG.CutReview

#print axioms TDCSG.CutReview.unitReading_iff
#print axioms TDCSG.CutReview.supported_iff
#print axioms TDCSG.CutReview.duplicate_profile
#print axioms TDCSG.CutReview.seven
#print axioms TDCSG.CutReview.five
#print axioms TDCSG.CutReview.dimension
#print axioms TDCSG.CutReview.exists_panel
#print axioms TDCSG.CutReview.anonymous_ranks
