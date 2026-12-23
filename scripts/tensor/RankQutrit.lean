/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Six-bit controls for paired rank reads and singleton recovery -/

open TDCSG TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tiling.SwitchCode
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace RankQutritCheck

/-- The order 0,4,5,3,4,1,0,2,5,1,3,2 allows five labelled reads. -/
noncomputable def cheap : Order 6 :=
  Equiv.ofBijective (fun p ↦ if p.2 then ![6, 9, 11, 10, 4, 8] p.1 else
    ![0, 5, 7, 3, 1, 2] p.1) (by
      simp only [Function.Bijective, Function.Injective, Function.Surjective]
      decide)

def rows (e : Order 6) (x : Fin 12) : Word 6 := walk e (fun _ ↦ false) x.val

theorem five_reads : Separates (rows cheap ∘ ![1, 4, 6, 7, 10]) := by
  rw [separates_iff _ 0]
  intro y hy ht he
  have h₁ : y 3 + (y 4 + y 5) = 0 := by
    simpa [mass, Fin.sum_univ_succ, rows, walk, cheap] using he 1
  have h₂ : y 1 + (y 3 + y 5) = 0 := by
    simpa [mass, Fin.sum_univ_succ, rows, walk, cheap] using he 2
  have h₃ : y 0 + (y 1 + (y 3 + y 5)) = 0 := by
    simpa [mass, Fin.sum_univ_succ, rows, walk, cheap] using he 3
  have h₄ : y 0 + (y 2 + y 3) = 0 := by
    simpa [mass, Fin.sum_univ_succ, rows, walk, cheap] using he 4
  have := Set.mem_Icc.mp (hy 5)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
  funext i
  fin_cases i <;> norm_num at * <;> omega

set_option maxHeartbeats 1000000 in
theorem induced : Function.Injective (rows cheap) ∧ ∀ j, Local (m := 6) (rows cheap) j := by
  unfold Function.Injective Local
  decide

/-- The return trip starts with 1,0. The intermediate word at position
seven differs from every word of the ordinary prefix and suffix table. -/
def swapped := (FiniteSwitch.twice 6).trans (Equiv.swap 6 7)

theorem swapped_data : (∀ x, rows swapped 7 ≠ PatternSynthesis.row x) ∧
    (∀ i b, ∃ x, rows swapped x = PatternCapacity.word 6 i b) := by decide

/-- On each infinite orbit both read budgets occur on stable menus of
the same width with distinct rows. Only the second protects a qutrit. -/
theorem same_orbit {a b : ℕ} {r s : ℝ} {x : ℂ} (hi : (orbit a b r s x).Infinite) :
    ∃ z w : Fin 6 × Site → ℂ,
      (∀ p, z p ∈ orbit a b r s x ∧ w p ∈ orbit a b r s x) ∧
      MovableTable z (rows cheap) ∧ MovableTable w (rows swapped) ∧
      Function.Injective (rows cheap) ∧ Function.Injective (rows swapped) ∧
      Resolves z 5 ∧ ¬ Encodes z 3 ∧ Encodes w 3 ∧ ∀ q, Resolves w q ↔ 6 ≤ q := by
  obtain ⟨p, hp, ht⟩ := orbit_bank (m := 6) hi (by decide)
  have h₁ := ht cheap (fun _ ↦ false)
  have h₂ := ht swapped (fun _ ↦ false)
  have hr : Resolves (p ∘ linkLabel cheap (fun _ ↦ false)) 5 := resolves_iff.mpr
    ⟨_, fun i ↦ (h₁.at_center.2 _).mpr ⟨(![1, 4, 6, 7, 10] : Fin 5 → Fin 12) i, rfl⟩, five_reads⟩
  have hs : Supported (rows swapped) (PatternCapacity.column 6) := by
    intro i w hw
    unfold PatternCapacity.column at hw
    split at hw
    · next he => rcases he with rfl | rfl <;> exact swapped_data.2 _ _
    · contradiction
  have hc : Encodes (p ∘ linkLabel swapped (fun _ ↦ false)) 3 := by
    refine ⟨PatternCapacity.column 6, PatternCapacity.isCode 6, ?_,
      PatternCapacity.recoverable (by decide)⟩
    intro i w hw
    obtain ⟨t, rfl⟩ := hs i w hw
    exact (h₂.at_center.2 _).mpr ⟨t, rfl⟩
  refine ⟨_, _, fun _ ↦ ⟨hp _, hp _⟩, h₁, h₂, induced.1, ?_, hr,
    fun hz ↦ qutrit_no_five hz hr, hc, fun _ ↦ hc.read_iff (by decide) rfl h₂.at_center.2⟩
  unfold Function.Injective
  decide

theorem repeated {V : Fin 3 → Word 6 → ℂ} (hs : Supported (rows (consecutive 6)) V)
    (hc : IsCode V) (hr : ∀ j, Recoverable V {j}) : False := by
  obtain ⟨e, he⟩ := walk_directed (consecutive 6) (fun _ ↦ false)
  have H : Optimal (rows (consecutive 6)) e V := ⟨he, hs, hc, hr, by decide, rfl⟩
  exact (by decide : (0 : Fin 12) ≠ 2) (H.injective (by decide))

theorem no_fixed {z : Fin 6 × Site → ℂ} {V : Fin 3 → Word 6 → ℂ}
    (hs : ∀ i w, V i w ≠ 0 → Realizable z w) (hc : IsCode V)
    (hr : ∀ j, Recoverable V {j}) : Active V := by
  obtain ⟨e, v, hw⟩ := exists_covering_walk (by decide) z
  obtain ⟨d, hd⟩ := walk_directed e v
  have H : Optimal (fun x ↦ walk e v x.val) d V :=
    ⟨hd, fun i w h ↦ (hw _ (hs i w h)).imp fun _ h' ↦ h'.symm, hc, hr, by decide, rfl⟩
  exact H.active

theorem qubit {z : Fin 4 × Site → ℂ} (hc : Encodes z 2) : ¬Resolves z 3 :=
  fun hr ↦ absurd (hc.read_lower (by decide) rfl hr) (by decide)

/-- The last row of a covering walk can be absent entirely. -/
theorem all_but_last {m k q : ℕ} {z : Fin m × Site → ℂ} (hk : 2 ≤ k) (hm : m = 2 * k)
    (hc : Encodes z k) (e : Order m) (v : Word m)
    (ht : ∀ x : Fin (2 * m), x.val + 2 ≤ 2 * m → Realizable z (walk e v x.val)) :
    Resolves z q ↔ m ≤ q := by
  refine ⟨hc.read_lower hk hm, fun hq ↦ ?_⟩
  obtain ⟨f, hf, hu⟩ := after_first_short e v (by omega)
  exact (resolves_iff.mpr ⟨_, fun i ↦ ht (f i) (hu i), hf⟩).mono hq (by omega)

#print axioms after_first_short
#print axioms all_but_last
#print axioms Optimal.active
#print axioms Optimal.injective
#print axioms Optimal.local_bits
#print axioms Optimal.sharp_cost
#print axioms Optimal.diameter
#print axioms Optimal.isolated
#print axioms Optimal.paired
#print axioms paired_reads
#print axioms four_cube
#print axioms Encodes.read_lower
#print axioms Encodes.read_iff
#print axioms qutrit_no_five
#print axioms orbit_joint
#print axioms five_reads
#print axioms induced
#print axioms swapped_data
#print axioms same_orbit
#print axioms repeated
#print axioms no_fixed
#print axioms qubit

end RankQutritCheck
