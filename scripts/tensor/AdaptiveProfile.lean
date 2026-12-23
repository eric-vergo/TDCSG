/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks for adaptive labelled rank recovery -/

open TDCSG.Tensor.CrossingPower TDCSG.Tiling
open CutSynthesis CutSynthesis.Capacity StripLabels

namespace AdaptiveProfileCheck

theorem one_exchange (q : ℕ) :
    AdaptiveProfile.Extracts (relabel ![true, false]) q ↔ 3 ≤ q := by
  rw [AdaptiveProfile.relabel_extracts_iff (by decide : 2 ≤ 2)]
  have : ({i : Fin 2 | (![true, false] : Word 2) i = true} : Finset (Fin 2)).card = 1 := by
    decide
  rw [this]
  omega

theorem both_exchanged (q : ℕ) :
    AdaptiveProfile.Extracts (paired 2) q ↔ 2 ≤ q := by
  rw [paired, AdaptiveProfile.relabel_extracts_iff (by decide : 2 ≤ 2)]
  simp

theorem zero_queries : ¬ AdaptiveProfile.Extracts (paired 2) 0 := by
  rw [both_exchanged]
  decide

theorem complete_six : AdaptiveProfile.Extracts (full 6) 6 ∧
    ¬ AdaptiveProfile.Extracts (full 6) 5 := by
  rw [AdaptiveProfile.raised_extracts_iff (by decide), AdaptiveProfile.raised_extracts_iff (by decide)]
  decide

#print axioms AdaptiveProfile.transcript_length
#print axioms AdaptiveProfile.transcript_eq_of_agree
#print axioms AdaptiveProfile.extracts_iff_decoder
#print axioms AdaptiveProfile.of_fixed
#print axioms AdaptiveProfile.cyclic_adversary
#print axioms AdaptiveProfile.extracts_iff_of_cyclic_menu
#print axioms AdaptiveProfile.relabel_extracts_iff
#print axioms AdaptiveProfile.full_menu_extracts_iff
#print axioms AdaptiveProfile.raised_extracts_iff
#print axioms one_exchange
#print axioms both_exchanged
#print axioms zero_queries
#print axioms complete_six

end AdaptiveProfileCheck

namespace AdaptiveProfileCheck

open TDCSG.CriticalRadius TDCSG.Five TDCSG.Supercritical

/-- Swap the first two switches in the second half of the six-bit walk. -/
private def reversePair : Fin 6 × Bool ≃ Fin 12 :=
  (FiniteSwitch.twice 6).trans (Equiv.swap 6 7)

private def reversedRow (i : Fin 12) : Word 6 :=
  walk reversePair (fun _ ↦ false) i.val

/-- Each entry gives the next row after the listed distances, newest first.
Absent entries repeat row zero, including histories already identifying a word. -/
private def schedule : List (List ℕ × Fin 12) :=
  [([], 4), ([4], 0), ([2, 4], 2), ([2, 2, 4], 1), ([1, 2, 2, 4], 5), ([3, 2, 2, 4], 5),
    ([4, 2, 4], 3), ([3, 4, 2, 4], 5), ([5, 4, 2, 4], 5), ([4, 4], 1), ([3, 4, 4], 2),
    ([4, 3, 4, 4], 3), ([5, 4, 4], 2), ([4, 5, 4, 4], 3), ([3], 1), ([2, 3], 7),
    ([4, 2, 3], 0), ([1, 4, 2, 3], 3), ([3, 4, 2, 3], 5), ([2, 2, 3], 3),
    ([2, 2, 2, 3], 5), ([4, 2, 2, 3], 5), ([4, 3], 7), ([4, 4, 3], 3), ([2, 4, 4, 3], 5),
    ([4, 4, 4, 3], 5), ([2, 4, 3], 0), ([3, 2, 4, 3], 5), ([5, 2, 4, 3], 3),
    ([2], 0), ([2, 2], 1), ([1, 2, 2], 2), ([2, 1, 2, 2], 3), ([3, 2, 2], 2),
    ([2, 3, 2, 2], 3), ([4, 2], 2), ([2, 4, 2], 3), ([1, 2, 4, 2], 5), ([3, 2, 4, 2], 5),
    ([4, 4, 2], 1), ([3, 4, 4, 2], 5), ([5, 4, 4, 2], 5), ([1], 0), ([3, 1], 1),
    ([2, 3, 1], 2), ([1, 2, 3, 1], 3), ([5, 1], 5), ([5], 0), ([1, 5], 5), ([3, 5], 1),
    ([4, 3, 5], 2), ([5, 4, 3, 5], 3)]

private def index (history : List ℕ) : Fin 12 := (schedule.lookup history).getD 0

private def distances (w : Word 6) : ℕ → List ℕ
  | 0 => []
  | q + 1 =>
    let history := distances w q
    mismatches w (reversedRow (index history)) :: history

private def bits (w : Fin 64) : Word 6 := fun i ↦ w.val.testBit i.val

private theorem bits_surjective : Function.Surjective bits := by
  apply ((Fintype.bijective_iff_injective_and_card bits).mpr ⟨?_, by simp⟩).2
  have hn : ((List.finRange 64).map (fun w ↦ (List.finRange 6).map (bits w))).Nodup := by decide
  exact fun a b h ↦ List.inj_on_of_nodup_map hn (List.mem_finRange a) (List.mem_finRange b)
    (congrArg (List.map · (List.finRange 6)) h)

private theorem distances_injective : Function.Injective (fun w ↦ distances w 5) := by
  have hn : ((List.finRange 64).map (fun w ↦ distances (bits w) 5)).Nodup := by decide
  intro u v h
  obtain ⟨u, rfl⟩ := bits_surjective u
  obtain ⟨v, rfl⟩ := bits_surjective v
  exact congrArg bits
    (List.inj_on_of_nodup_map hn (List.mem_finRange u) (List.mem_finRange v) h)

/-- Five adaptive flattening ranks resolve all 64 terms whenever these rows are present. -/
theorem five_reads {z : Fin 6 × Site → ℂ} (hr : ∀ i, Realizable z (reversedRow i)) :
    ∃ next : AdaptiveProfile.Strategy z,
      Function.Injective (fun w ↦ AdaptiveProfile.transcript next w 5) := by
  choose θ t d h using hr
  let p (i : Fin 12) : Admissible z := ⟨(θ i, t i), _, _, h i⟩
  have hp (w : Word 6) (i : Fin 12) :
      profile z w (p i) = 4 ^ mismatches w (reversedRow i) := by
    rw [profile, physical, h i, (ranks _ _).2]
  let next (history : List ℕ) := p (index (history.map (Nat.log 4)))
  have he (w : Word 6) (q : ℕ) :
      (AdaptiveProfile.transcript next w q).map (Nat.log 4) = distances w q := by
    induction q with
    | zero => rfl
    | succ q ih =>
      simp [AdaptiveProfile.transcript, distances, next, hp, ih, Nat.log_pow (by decide : 1 < 4)]
  refine ⟨next, fun u v hu ↦ distances_injective ?_⟩
  simpa only [he] using congrArg (List.map (Nat.log 4)) hu

/-- A prescribed necklace orbit contains a stable instance with strict adaptive savings.
The same placement protects a qutrit and has fixed query threshold six. -/
theorem reversed_orbit (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin 6 × Site → ℂ,
      (∀ p, z p ∈ TDCSG.orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableTable z reversedRow ∧ Encodes z 3 ∧
      (∀ q, RankGaps.Resolves z q ↔ 6 ≤ q) ∧
      ∃ next : AdaptiveProfile.Strategy z,
        Function.Injective (fun w ↦ AdaptiveProfile.transcript next w 5) := by
  obtain ⟨z, hz, ht⟩ := exists_orbit_walk (by decide) seed hs reversePair
    (fun _ ↦ false)
  have hr (i) := (ht.at_center.2 _).mpr ⟨i, rfl⟩
  obtain ⟨hc, hs, hd⟩ := common_code (by decide : 2 ≤ 3)
  have he : Encodes z 3 := by
    refine ⟨PatternCapacity.column 6, hc, fun i w hw ↦ ?_, fun i ↦ (hd {i}).mpr (by simp)⟩
    have hw' := (hs i w hw).2.1 (fun _ ↦ true)
    obtain ⟨r, hEven, rfl⟩ := (paired_menu (by decide : 0 < 3) w).mp hw'
    have hEvenRows : ∀ i : Fin 12, i.val % 2 = 0 →
        PatternSynthesis.row i = reversedRow i := by decide
    rw [hEvenRows r hEven]
    exact hr r
  exact ⟨z, hz, ht, he, fun _ ↦ he.read_iff (by decide) rfl ht.at_center.2, five_reads hr⟩

#print axioms distances_injective
#print axioms five_reads
#print axioms reversed_orbit

end AdaptiveProfileCheck
