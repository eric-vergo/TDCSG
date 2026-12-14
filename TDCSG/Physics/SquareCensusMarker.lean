/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusPhase
public import Mathlib.GroupTheory.Perm.Sign

/-!
# A common phase reference for the short strings

Two nonfree strings together omit some site, so their relative residue
shift must vanish. Reduce their occupancies modulo four and keep exactly
these letters in a reference string. This reference may be empty.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset

namespace TDCSG.Physics.ActionReadout.Square.Census

variable {k t : ℕ} {B : Erasure} {x y : Slots k} {ψ : Frequency B} {z : Slots t}

/-- Equality of the diagonal characters, even for different lengths. -/
def Matches (y : Slots k) (z : Slots t) : Prop :=
  ∀ d : diagonal, character y d.val = character z d.val

/-- A phase reference with support common to all short strings in the sector. -/
structure Marker (B : Erasure) (x : Slots k) (ψ : Frequency B) (z : Slots t) : Prop where
  value : ∀ d : diagonal, character z d.val = extension B x ψ d
  common : ∀ y ∈ sector B x ψ, ¬Free y → ∀ i, ∃ j, y j = z i

theorem Marker.mem (hz : Marker B x ψ z) (y : Slots k) :
    y ∈ sector B x ψ ↔ Matches y z := by
  classical
  simp [sector, Matches, hz.value]

theorem Marker.restrict (hz : Marker B x ψ z) (b : B.group) :
    character z b = character x b := by
  let d : diagonal := ⟨_, erased_le B b.property⟩
  have he : (d : Residual B) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr b.property
  simpa only [extension, he, AddChar.map_zero_eq_one, mul_one] using hz.value d

theorem Matches.move (h : Matches y z) (w : Word) (hw : perm w ∘ z = z) :
    Matches (perm w ∘ y) z := by
  intro d
  have he : character (perm w ∘ y) d.val = character (perm w ∘ z) d.val :=
    h ⟨_, diagonal_normal w d.val d.property⟩
  rwa [hw] at he

private theorem short_le (hy : ¬Free y) : #{s | occ y s ≠ 0} ≤ 2 := by
  rw [free_iff] at hy
  omega

theorem exists_marker (hy : y ∈ sector B x ψ) (hf : ¬Free y) : ∃ t, ∃ z : Slots t,
    Marker B x ψ z := by
  classical
  let m : Counts := fun i ↦ occ y i % 4
  let n := ∑ i, m i
  have hpos : 0 < #{z : Slots n | occ z = m} := by
    rw [card_occ _ rfl]
    exact Nat.multinomial_pos _ _
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  have hzm := (mem_filter.mp hz).2
  have hp : phase m = phase (occ y) :=
    (phase_eq_iff _ _).mpr ⟨0, fun i ↦ by simp [m]⟩
  refine ⟨n, z, fun d ↦ ?_, fun v hv hg i ↦ ?_⟩
  · rw [← phase_occ, hzm, hp, phase_occ]
    exact (mem_filter.mp hy).2 d
  · have he : phase (occ y) = phase (occ v) := by
      refine AddChar.ext _ _ fun d ↦ ?_
      rw [phase_occ, phase_occ, (mem_filter.mp hy).2 d, (mem_filter.mp hv).2 d]
    obtain ⟨a, ha⟩ := (phase_eq_iff _ _).mp he
    have hc : #(univ.filter (fun s ↦ occ y s ≠ 0) ∪ univ.filter (fun s ↦ occ v s ≠ 0)) <
        #(univ : Finset Site) :=
      (card_union_le _ _).trans_lt ((Nat.add_le_add (short_le hf) (short_le hg)).trans_lt
        (by decide))
    obtain ⟨s, _, hs⟩ := exists_mem_notMem_of_card_lt_card hc
    have hs' : occ y s = 0 ∧ occ v s = 0 := by simpa using hs
    have h0 := ha s
    rw [hs'.1, hs'.2] at h0
    have hne := (occ_ne_zero z (z i)).mpr ⟨i, rfl⟩
    rw [hzm] at hne
    change occ y (z i) % 4 ≠ 0 at hne
    rw [ha] at hne
    apply (occ_ne_zero _ _).mp
    omega

private theorem conjugator (a b : Site) (hab : a ≠ b) :
    ∃ u, perm u a = 4 ∧ perm u b = 5 := by
  have hex : ∀ i j : Site, i ≠ j → ∃ r : Site,
      Function.Injective (![i, j, r] : Fin 3 → Site) := by
    unfold Function.Injective
    decide +kernel
  obtain ⟨r, hr⟩ := hex a b hab
  obtain ⟨u, hu⟩ := three_transitive ![a, b, r] ![4, 5, 1] hr
    (by unfold Function.Injective; decide +kernel)
  exact ⟨u, hu 0, hu 1⟩

/-- A literal odd lifted word fixing both strings with zero local counters. -/
theorem Marker.cancel (hz : Marker B x ψ z) (hy : y ∈ sector B x ψ) (hf : ¬Free y) :
    ∃ w, Equiv.Perm.sign (perm w) = -1 ∧ perm w ∘ z = z ∧ perm w ∘ y = y ∧
      gain w z = 1 ∧ gain w y = 1 := by
  obtain ⟨s, hs, _, hc⟩ := exists_subsuperset_card_eq (subset_univ _) (short_le hf) (by decide)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  obtain ⟨u, hu, hb⟩ := conjugator a b hab
  let w := u ++ [A] ++ undo u
  have he (i : Site) (hi : i ∈ ({a, b} : Finset Site)) : perm w i = i ∧ ticks w i = 0 := by
    have hm : dest [A] (dest u i) = dest u i ∧ ticks [A] (dest u i) = 0 := by
      change dest [A] (perm u i) = perm u i ∧ ticks [A] (perm u i) = 0
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [hu]; exact ⟨rfl, rfl⟩
      · rw [hb]; exact ⟨rfl, rfl⟩
    change dest w i = i ∧ ticks w i = 0
    unfold w
    rw [dest_append, dest_append, hm.1, dest_undo, ticks_append, dest_append,
      hm.1, ticks_append, hm.2, add_zero, ticks_undo]
    exact ⟨rfl, rfl⟩
  have h₁ (j : Fin k) := he (y j) (hs (mem_filter.mpr
    ⟨mem_univ _, (occ_ne_zero _ _).mpr ⟨j, rfl⟩⟩))
  have h₂ (i : Fin t) : perm w (z i) = z i ∧ ticks w (z i) = 0 := by
    obtain ⟨j, hj⟩ := hz.common y hy hf i
    rw [← hj]
    exact h₁ j
  refine ⟨w, ?_, funext fun i ↦ (h₂ i).1, funext fun j ↦ (h₁ j).1,
    by simp [gain, fun i ↦ (h₂ i).2], by simp [gain, fun i ↦ (h₁ i).2]⟩
  rw [show w = u ++ [A] ++ undo u by rfl, Nine.perm_append, Nine.perm_append, Nine.perm_undo,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_letter]
  simp

end TDCSG.Physics.ActionReadout.Square.Census
