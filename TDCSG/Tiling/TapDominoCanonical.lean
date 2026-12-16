/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoBasic
import all TDCSG.Tiling.ArcGridSpan

/-! # Tight packing of cyclic tap pairs -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid

namespace TDCSG.Tiling.TapDomino

variable {m p q B : ℕ} {tap : Fin m → ℕ} {T : Fin (2 * m) → Word m}

private theorem packed (hi : Function.Injective (edge tap)) (h : ∀ j, tap j + 1 < 2 * m) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j, tap j = 2 * (σ j).val := by
  let f (e : Fin m × Fin 2) : Fin (2 * m) :=
    ⟨edge tap e, by unfold edge; have := h e.1; omega⟩
  have hf : Function.Injective f := fun _ _ he ↦ hi (congrArg Fin.val he)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [Nat.mul_comm]⟩
  have heven (n : ℕ) (hn : n < m) : ∃ j, tap j = 2 * n := by
    induction n with
    | zero =>
      obtain ⟨⟨j, b⟩, he⟩ := hb.2 ⟨0, by omega⟩
      have hj : tap j + b.val = 0 := congrArg Fin.val he
      exact ⟨j, by omega⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      obtain ⟨⟨j, b⟩, he⟩ := hb.2 ⟨2 * (n + 1), by omega⟩
      have hj : tap j + b.val = 2 * (n + 1) := congrArg Fin.val he
      have hne : tap j ≠ tap k + 1 := by
        intro ht
        have heq : (j, (0 : Fin 2)) = (k, (1 : Fin 2)) :=
          hi (by simp [edge, ht])
        simp at heq
      exact ⟨j, by omega⟩
  choose s hs using fun i : Fin m ↦ heven i.val i.isLt
  have hsi : Function.Injective s := by
    intro i j he
    have eq := hs i
    rw [he, hs j] at eq
    omega
  let σ := Equiv.ofBijective s ⟨hsi, Finite.surjective_of_injective hsi⟩
  refine ⟨σ.symm, fun j ↦ ?_⟩
  change tap j = 2 * (σ.symm j).val
  rw [← hs, show s (σ.symm j) = j from σ.apply_symm_apply j]

private theorem shift_bound (hm : 0 < m) (hq : q = 2 * m ∨ q = 2 * m + 1)
    (hi : Function.Injective (fun e ↦ edge tap e % q)) :
    ∃ c, ∀ j, (c + tap j) % q + 1 < 2 * m := by
  have hq' : 0 < q := by omega
  rcases hq with hq | hq
  · let k : Fin m := ⟨0, hm⟩
    let c := q - tap k % q
    have hk : (c + tap k) % q = 0 := by
      rw [← Nat.add_mod_mod c (tap k), show c + tap k % q = q by
        dsimp [c]; have := Nat.mod_lt (tap k) hq'; omega, Nat.mod_self]
    refine ⟨c, fun j ↦ ?_⟩
    have hj := Nat.mod_lt (c + tap j) hq'
    by_contra! h
    have he : c + (tap j + 1) ≡ c + tap k [MOD q] := by
      rw [Nat.ModEq, ← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega),
        show (c + tap j) % q + 1 = q by omega, Nat.mod_self, hk]
    have heq : (j, (1 : Fin 2)) = (k, (0 : Fin 2)) := hi (he.add_left_cancel' c)
    simp at heq
  · let f (e) : Fin q := ⟨edge tap e % q, Nat.mod_lt _ hq'⟩
    have hn : ¬ Function.Surjective f := by
      intro hs
      have := Fintype.card_le_of_surjective f hs
      simp at this
      omega
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨y, hy⟩ := hn
    let c := q - 1 - y.val
    have hall (e) : (c + edge tap e) % q ≠ q - 1 := by
      intro h
      have he : c + edge tap e ≡ c + y.val [MOD q] := by
        rw [Nat.ModEq, h, show c + y.val = q - 1 by dsimp [c]; omega, Nat.mod_eq_of_lt (by omega)]
      apply hy e
      apply Fin.ext
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] using he.add_left_cancel' c
    refine ⟨c, fun j ↦ ?_⟩
    have hj := Nat.mod_lt (c + tap j) hq'
    have h₀ : (c + tap j) % q ≠ q - 1 := hall (j, 0)
    have h₁ : (c + (tap j + 1)) % q ≠ q - 1 := hall (j, 1)
    rw [← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega),
      Nat.mod_eq_of_lt (by omega)] at h₁
    omega

/-- Every realizing list at either tight denominator is the even progression up to
a common rotation of the time residues and a permutation of the columns. -/
theorem canonical (hm : 0 < m) (hi : Function.Injective T) (hq : q = 2 * m ∨ q = 2 * m + 1)
    (h : ReadsAt T ((p : ℝ) / q) tap) :
    ∃ c, ∃ σ : Equiv.Perm (Fin m), ∀ j, (c + tap j) % q = 2 * (σ j).val := by
  have hr := residues_injective hm hi (by omega) h
  obtain ⟨c, hc⟩ := shift_bound hm hq hr
  let t := fun j ↦ (c + tap j) % q
  refine ⟨c, packed (tap := t) ?_ hc⟩
  intro e d he
  have hmod (u) : (c + edge tap u) % q = edge t u % q := by
    simp only [edge, t, ← add_assoc, Nat.mod_add_mod]
  have heq : c + edge tap e ≡ c + edge tap d [MOD q] := by
    rw [Nat.ModEq, hmod, hmod d, he]
  exact hr (heq.add_left_cancel' c)

/-- With independent phases, a full row set can be tested using only the even taps
and a column permutation. -/
theorem reads_iff (hm : 0 < m) (hi : Function.Injective T) (hpq : p < q)
    (hq : q = 2 * m ∨ q = 2 * m + 1) :
    (∃ tap, ReadsAt T ((p : ℝ) / q) tap) ↔
      ∃ σ : Equiv.Perm (Fin m), ReadsAt T ((p : ℝ) / q) (fun j ↦ 2 * (σ j).val) := by
  refine ⟨?_, fun ⟨_, h⟩ ↦ ⟨_, h⟩⟩
  rintro ⟨tap, h⟩
  obtain ⟨c, σ, he⟩ := canonical hm hi hq h
  refine ⟨σ, ?_⟩
  rw [← funext he, readsAt_mod_taps hpq, readsAt_shift]
  exact h

/-- Every feasible table, including any fixed mask, has the same sharp minimum span. -/
theorem span_iff (hm : 0 < m) (hi : Function.Injective T) (hpq : p < q)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (v : Word m) :
    (∃ tap, SpanLE tap B ∧ ReadsAt (masked T v) ((p : ℝ) / q) tap) ↔
      2 * m - 2 ≤ B ∧ ∃ tap, ReadsAt (masked T v) ((p : ℝ) / q) tap := by
  have hv := masked_injective hi v
  constructor
  · rintro ⟨tap, hs, h⟩
    exact ⟨span_ge hm hv h hs, tap, h⟩
  · rintro ⟨hB, h⟩
    obtain ⟨σ, he⟩ := (reads_iff hm hv hpq hq).mp h
    exact ⟨_, fun j k ↦ by have := (σ j).isLt; omega, he⟩

end TDCSG.Tiling.TapDomino
