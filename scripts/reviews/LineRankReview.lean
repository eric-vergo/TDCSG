/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks of the line and rank bounds -/

open TDCSG TDCSG.CriticalRadius TDCSG.Tiling TDCSG.Tiling.Distance
open TDCSG.Tensor.CrossingPower TDCSG.Physics.Code
open CutSynthesis CutSynthesis.Capacity CutSynthesis.RankGaps
open scoped ComplexConjugate

namespace TDCSG.LineRankReview

/-- The last walk row is unnecessary for the universal upper bound on this placement. -/
theorem strip_reads {m : ℕ} (hm : 0 < m) : Resolves (OffLine.placement m) m := by
  obtain ⟨f, hsep, hl⟩ := after_first_short (FiniteSwitch.twice m) (fun _ ↦ false) hm
  refine resolves_iff.mpr ⟨_, fun i ↦ ?_, hsep⟩
  rw [FiniteSwitch.twice_walk]
  exact OffLine.strip_row (f i) (hl i)

/-- Even with one row absent, the strip has the exact read threshold at minimum width. -/
theorem strip_read_iff {k q : ℕ} (hk : 2 ≤ k) :
    Resolves (OffLine.placement (2 * k)) q ↔ 2 * k ≤ q :=
  ⟨(OffLine.strip_encodes (by omega : 0 < k)).read_lower hk rfl,
    fun hq ↦ (strip_reads (by omega : 0 < 2 * k)).mono hq (by omega)⟩

/-- A single injective placement simultaneously attains the width, off-line and read bounds. -/
theorem strip_joint {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (OffLine.placement (2 * k)) ∧ Encodes (OffLine.placement (2 * k)) k ∧
      offLine (OffLine.placement (2 * k)) (0, 1) = 4 * k - 2 ∧
      ∀ q, Resolves (OffLine.placement (2 * k)) q ↔ 2 * k ≤ q := by
  refine ⟨OffLine.strip_injective.comp (linkLabel _ _).injective,
    OffLine.strip_encodes (by omega), ?_, fun _ ↦ strip_read_iff hk⟩
  have := OffLine.strip_count (m := 2 * k) (by omega)
  omega

/-- The last row is absent because the short prefix saturates the geometric bound. -/
theorem strip_menu {m : ℕ} (hm : 0 < m) (w : Word m) :
    Realizable (OffLine.placement m) w ↔
      ∃ i : Fin (2 * m), i.val + 2 ≤ 2 * m ∧ w = PatternSynthesis.row i := by
  refine ⟨?_, fun ⟨i, hi, hw⟩ ↦ hw ▸ OffLine.strip_row i hi⟩
  intro hw
  by_contra! hn
  have hcount := OffLine.strip_count (m := m) hm
  have hbound := OffLine.words (z := OffLine.placement m) (0, 1) one_ne_zero
  let f : Fin ((2 * m - 1) + 1) → {v : Word m // Realizable (OffLine.placement m) v} :=
    Fin.lastCases ⟨w, hw⟩ fun i ↦
      have hi := i.isLt
      ⟨PatternSynthesis.row ⟨i.val, by omega⟩,
        OffLine.strip_row ⟨i.val, by omega⟩ (show i.val + 2 ≤ 2 * m by omega)⟩
  have hf : Function.Injective f := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp
    · intro h
      have hj := j.isLt
      exact (hn ⟨j.val, by omega⟩ (show j.val + 2 ≤ 2 * m by omega)
        (by simpa [f] using congrArg Subtype.val h)).elim
    · intro h
      have hi := i.isLt
      exact (hn ⟨i.val, by omega⟩ (show i.val + 2 ≤ 2 * m by omega)
        (by simpa [f] using (congrArg Subtype.val h).symm)).elim
    · intro h
      have hi := i.isLt
      have hj := j.isLt
      have he : PatternSynthesis.row ⟨i.val, by omega⟩ =
          PatternSynthesis.row (m := m) ⟨j.val, by omega⟩ := by
        simpa [f] using congrArg Subtype.val h
      exact congrArg Fin.castSucc (Fin.ext (congrArg (Fin.val (n := 2 * m))
        (PatternSynthesis.row_injective m he)))
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at hcard
  omega

/-- A menu of the maximum size needs one more off-line site than the strip. -/
theorem complete_menu_cost {m : ℕ} {z : Fin m × Site → ℂ} {l : ℂ × ℂ}
    (hl : l.2 ≠ 0) {T : Fin (2 * m) → Word m} (hi : Function.Injective T)
    (ht : ∀ i, Realizable z (T i)) : 2 * m - 1 ≤ offLine z l := by
  let f (i : Fin (2 * m)) : {v : Word m // Realizable z v} := ⟨T i, ht i⟩
  have hc := Nat.card_le_card_of_injective f
    (fun _ _ he ↦ hi (congrArg Subtype.val he))
  rw [Nat.card_fin] at hc
  have hb := OffLine.words (z := z) l hl
  omega

/-- The shortest strip cannot carry a stable menu with all rows distinct. -/
theorem strip_no_complete_menu {m : ℕ} (hm : 0 < m) {T : Fin (2 * m) → Word m}
    (hi : Function.Injective T) : ¬StableTable (OffLine.placement m) T := by
  intro ht
  have hb := complete_menu_cost (l := (0, 1)) one_ne_zero hi
    (fun i ↦ (ht.at_center.2 _).mpr ⟨i, rfl⟩)
  have hc := OffLine.strip_count hm
  omega

/-- Dimension one can correct loss of the entire one-bit register on a line. -/
theorem dimension_one : Encodes (OffLine.placement 1) 1 ∧
    offLine (OffLine.placement 1) (0, 1) = 0 := by
  let w := PatternSynthesis.row (m := 1) 0
  classical
  let V : Fin 1 → Word 1 → ℂ := fun _ v ↦ if v = w then 1 else 0
  have hV : IsCode V := by
    intro i j
    have hij : i = j := Subsingleton.elim i j
    simp [V, overlap, hij]
  refine ⟨⟨V, hV, ?_, ?_⟩, ?_⟩
  · intro i v hv
    have he : v = w := by by_contra hn; exact hv (ite_eq_right hn)
    exact he ▸ OffLine.strip_row (m := 1) 0 (by decide)
  · intro t
    refine hV.recoverable_iff.mpr (detects_iff.mpr fun a b ↦ ⟨unitGram V {t} a b 0 0, ?_⟩)
    intro i j
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1), ite_eq_left rfl]
  · have := OffLine.strip_count (m := 1) (by decide)
    omega

/-- The same encoder and stable menu on one infinite orbit enforce both lower bounds. -/
theorem orbit_joint_bounds {a b k : ℕ} {r s : ℝ} {x : ℂ}
    (hi : (orbit a b r s x).Infinite) (hk : 2 ≤ k) :
    ∃ z : Fin (2 * k) × Site → ℂ, (∀ p, z p ∈ orbit a b r s x) ∧
      Function.Injective z ∧ Encodes z k ∧ (∀ l, 4 * k ≤ offLine z l + 2) ∧
      ∀ q, Resolves z q ↔ 2 * k ≤ q := by
  obtain ⟨z, ho, ht, hc, hr⟩ := Capacity.orbit_joint hi hk (m := 2 * k) rfl
  exact ⟨z, ho, ht.at_center.1, hc, hc.four_mul_le_offLine hk, hr⟩

#print axioms Encodes.four_mul_le_offLine
#print axioms Capacity.offLine_minimum
#print axioms Carries.offLine
#print axioms Unlimited.offLine
#print axioms OffLine.ordered_prefix
#print axioms Encodes.read_lower
#print axioms Encodes.read_iff
#print axioms Capacity.orbit_joint
#print axioms after_first_short
#print axioms strip_joint
#print axioms strip_menu
#print axioms complete_menu_cost
#print axioms strip_no_complete_menu
#print axioms dimension_one
#print axioms orbit_joint_bounds

end TDCSG.LineRankReview
