/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusSharp
public import TDCSG.Physics.SquareCensusProfiles

/-!
# Capacity as a finite maximum of minimum free ranks

The full projective label admits a purely arithmetic test involving
only weakly increasing quintuples of residues, at every length.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped Fin.CommRing

namespace TDCSG.Physics.ActionReadout.Square

open scoped Classical in
/-- The exact capacity, in logical dimensions. -/
def capacity (B : Erasure) (k : ℕ) : ℕ :=
  univ.sup' univ_nonempty fun x : Slots k ↦
    univ.inf' univ_nonempty fun ψ : Frequency B ↦
      (freeSector B x ψ).card / (stabilizer B x).card

theorem achievable_iff_le (B : Erasure) (k b : ℕ) : Achievable B k b ↔ b ≤ capacity B k := by
  classical
  simp only [capacity, le_sup'_iff, le_inf'_iff, mem_univ, true_and, forall_const,
    Nat.le_div_iff_mul_le (stabilizer_pos B _), achievable_iff_free, mul_comm b]

theorem isGreatest_capacity (B : Erasure) (k : ℕ) :
    IsGreatest {b | Achievable B k b} (capacity B k) :=
  ⟨(achievable_iff_le _ _ _).mpr le_rfl, fun _ h ↦ (achievable_iff_le _ _ _).mp h⟩

namespace Census

variable {k : ℕ}

/-- Parity is sufficient for a diagonal character to occur among the
extensions. Its sector of length-k strings can still be empty. -/
theorem exists_projective_frequency (x : Slots k) (m : Counts)
    (hp : (∑ i, m i) % 2 = k % 2) :
    ∃ ψ : Frequency projective, phase m = extended projective x ψ := by
  let f := AddChar.toAddMonoidHomEquiv (phase m / phase (occ x))
  have hf : hidden projective ≤ f.ker := by
    intro d hd
    have h : d.val ∈ scalars := hd
    have hc : d.val = fun _ ↦ d.val 0 := funext fun i ↦ h.2 i 0
    have hv := (scalar_diagonal _).mp (hc ▸ h.1)
    have he : phase m d = phase (occ x) d := by
      change root (∑ i, m i • d.val i) = root (∑ i, occ x i • d.val i)
      rw [hc, ← Finset.sum_smul, ← Finset.sum_smul, sum_occ]
      apply congrArg root
      rcases hv with e | e
      · simp [e]
      · rw [e]
        apply Fin.ext
        simp only [nsmul_eq_mul, Fin.val_mul, Fin.val_natCast, show (4 : Fin 8).val = 4 by rfl]
        omega
    change phase m d * phase (occ x) (-d) = 1
    rw [he, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift _ f hf),
    AddChar.ext _ _ fun d ↦ ?_⟩
  change phase m d = character x d.val * (phase m d * phase (occ x) (-d))
  rw [← phase_occ, mul_left_comm, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, mul_one]

/-- A free rank lower bound on all sorted quintuples of the required parity. -/
def FloorTest (k q : ℕ) : Prop :=
  ∀ a b c d e : Fin 4, a ≤ b → b ≤ c → c ≤ d → d ≤ e →
    (a.val + b.val + c.val + d.val + e.val) % 2 = k % 2 →
    q ≤ rank k 3 [0, a.val, b.val, c.val, d.val, e.val]

theorem FloorTest.bound {q : ℕ} (h : FloorTest k q) (B : Erasure)
    (x : Slots k) (ψ : Frequency B) : q ≤ (freeSector B x ψ).card := by
  obtain ⟨r, hr⟩ := phase_bijective.surjective (extended B x ψ)
  obtain ⟨hp, _, hf⟩ := profile_counts (r := r) hr
  rw [hf]
  apply sorted_test (fun l ↦ l.sum % 2 = k % 2 → q ≤ rank k 3 l) r _ hp
  simpa [FloorTest, add_assoc] using h

/-- No group or complex arithmetic occurs in the test on the right. -/
theorem projective_iff (k b : ℕ) : Achievable projective k b ↔ FloorTest k (120 * b) := by
  let x : Slots k := fun _ ↦ 0
  rw [projective_iff_free x]
  refine ⟨fun h a b c d e _ _ _ _ hp ↦ ?_, fun h ↦ h.bound _ _⟩
  let m : Counts := ![0, a.val, b.val, c.val, d.val, e.val]
  have hs : (∑ i, m i) % 2 = k % 2 := by
    simpa [m, Site, Fin.sum_univ_succ, add_assoc] using hp
  obtain ⟨ψ, he⟩ := exists_projective_frequency x m hs
  have hh := h ψ
  rw [card_freeSector he [0, 1, 2, 3, 4, 5] (by decide) (by decide)] at hh
  exact hh

end Census

end TDCSG.Physics.ActionReadout.Square
