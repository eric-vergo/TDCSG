/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodeScale

/-!
# Sharpness of the cyclic burst guarantee

Take the last wire of block zero, all of blocks one and two, and the
first wire of block three. An erased outcome of positive probability for
one logical basis state is impossible for the other. Thus the diagonal
Knill–Laflamme test already fails at length `2 * m + 2`.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.Code.Scale

variable {m : ℕ} [NeZero m]

/-- Last offset within a block. -/
def lastOffset (m : ℕ) [NeZero m] : Fin m := ⟨m - 1, by have := NeZero.ne m; omega⟩

/-- One extra site beyond the full guaranteed arc. -/
def longer (m : ℕ) [NeZero m] : Finset (Wire m) :=
  insert (3, 0) (arc 0 (lastOffset m))

theorem longer_card (m : ℕ) [NeZero m] : (longer m).card = 2 * m + 2 := by
  rw [longer, Finset.card_insert_of_notMem, arc_card]
  intro h
  have hh := arc_burst 0 (lastOffset m) _ h
  simp at hh

/-- The outcome observed on the unshifted first seed. -/
def outcome (m : ℕ) [NeZero m] : longer m → Bool := (table (longer m)).lost (false, 0, 0)

private theorem starts : ∀ (b : Bool) (q : Fin 6),
    six b (q + block 0) = false → six b (q + block 1) = true →
    six b (q + block 2) = false → six b (q + block 3) = true → b = false ∧ q = 0 := by
  decide

private theorem unique_outcome (p : Bool × Phase m)
    (he : (table (longer m)).lost p = outcome m) : p = (false, 0, 0) := by
  obtain ⟨b, r, q⟩ := p
  have ht : (0, lastOffset m) ∈ longer m := by simp [longer, arc]
  have h1 : (1, (0 : Fin m)) ∈ longer m := by simp [longer, arc]
  have h2 : (2, (0 : Fin m)) ∈ longer m := by
    simp [longer, arc, show (1 : Fin 12) + 1 = 2 by decide]
  have h3 : (3, (0 : Fin m)) ∈ longer m := Finset.mem_insert_self ..
  have hzero : ∀ s : Fin m, carry s 0 = 0 := fun s => by simp [carry, not_le.mpr s.isLt]
  have hr : ∀ k : Fin m, carry 0 k = 0 := fun k => by simp [carry, not_le.mpr k.isLt]
  have h₀ := congrFun he ⟨_, ht⟩
  have h₁ := congrFun he ⟨_, h1⟩
  have h₂ := congrFun he ⟨_, h2⟩
  have h₃ := congrFun he ⟨_, h3⟩
  simp only [table, word, outcome, hzero, hr, add_zero, zero_add] at h₀ h₁ h₂ h₃
  have hz : r = 0 := by
    by_contra hn
    have hc : carry r (lastOffset m) = 1 := by
      unfold carry lastOffset
      have hne : r.val ≠ 0 := fun e => hn (Fin.ext e)
      rw [ite_eq_left (by simp; omega)]
    rw [hc, show block 0 + 1 = block 1 by decide, h₁] at h₀
    exact (by decide : six false (block 1) ≠ six false (block 0)) h₀
  subst r
  rw [hr, add_zero] at h₀
  obtain ⟨rfl, rfl⟩ := starts b q h₀ h₁ h₂ h₃
  rfl

private theorem outcome_amplitude (m : ℕ) [NeZero m] (x : Bool → ℂ)
    (r : {p // p ∉ longer m} → Bool) :
    (table (longer m)).encode x (outcome m) r =
      if (table (longer m)).kept (false, 0, 0) = r then x false * uniform (Phase m) else 0 := by
  unfold Patch.encode
  rw [Finset.sum_eq_single (false, 0, 0)]
  · simp [outcome]
  · exact fun p _ hp => ite_eq_right fun he => hp (unique_outcome p he.2)
  · simp

/-- An entry of the reduced density matrix on the lost sites. -/
def probability (m : ℕ) [NeZero m] (b : Bool) : ℂ :=
  let f := (table (longer m)).encode (ket b) (outcome m)
  overlap f f

/-- The same lost outcome has probability `1 / (6m)` versus zero.
Hence the lost state depends on the logical symbol. -/
theorem longer_leaks (m : ℕ) [NeZero m] :
    (Fintype.card (Phase m) : ℂ) * probability m false = 1 ∧ probability m true = 0 := by
  unfold probability overlap
  dsimp only
  simp_rw [outcome_amplitude]
  constructor
  · rw [Finset.sum_eq_single ((table (longer m)).kept (false, 0, 0))]
    · simpa [ket] using uniform_normalized (Phase m)
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · simp [ket]

end TDCSG.Physics.Code.Scale
