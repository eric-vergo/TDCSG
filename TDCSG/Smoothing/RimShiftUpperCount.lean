/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimShiftUpperBasic

/-!
# Counting words with repeated cyclic substrings
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

variable {α : Type} {N : ℕ}

private theorem repeat_forward {z : List α}
    (hz : Repeated z) (hl : z.length = N) :
    ∃ a < N, ∃ s, 0 < s ∧ s ≤ N / 2 ∧
      ∀ k < N / 3, (z.rotate a)[k]? = (z.rotate a)[k + s]? := by
  subst N
  obtain ⟨a, b, hn, he⟩ := hz
  have ordered {a b : Fin z.length} (hab : a.val < b.val)
      (he : ∀ k : Fin (z.length / 3),
        z[(k.val + a.val) % z.length]? = z[(k.val + b.val) % z.length]?) :
      ∃ a < z.length, ∃ s, 0 < s ∧ s ≤ z.length / 2 ∧
        ∀ k < z.length / 3, (z.rotate a)[k]? = (z.rotate a)[k + s]? := by
    have ha := a.isLt
    have hb := b.isLt
    by_cases h : b.val - a.val ≤ z.length / 2
    · refine ⟨a.val, ha, b.val - a.val, by omega, h, ?_⟩
      intro k hk
      rw [List.getElem?_rotate (by omega), List.getElem?_rotate (by omega),
        show k + (b.val - a.val) + a.val = k + b.val by omega]
      exact he ⟨k, hk⟩
    · refine ⟨b.val, hb, z.length + a.val - b.val, by omega, by omega, ?_⟩
      intro k hk
      rw [List.getElem?_rotate (by omega), List.getElem?_rotate (by omega),
        show k + (z.length + a.val - b.val) + b.val = k + a.val + z.length by omega,
        Nat.add_mod_right]
      exact (he ⟨k, hk⟩).symm
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact ordered h he
  · exact (hn (Fin.ext h)).elim
  · exact ordered h fun k ↦ (he k).symm

private theorem reconstruct {x y : List α} {s : ℕ}
    (hx : x.length = N) (hy : y.length = N) (hs : 0 < s) (hb : s ≤ N / 2)
    (hrx : ∀ i < N / 3, x[i]? = x[i + s]?) (hry : ∀ i < N / 3, y[i]? = y[i + s]?)
    (ht : ∀ i, N / 3 ≤ i → i < N → x[i]? = y[i]?) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  have he (j k : ℕ) (h : N - j = k) (hj : j < N) : x[j]? = y[j]? := by
    induction k using Nat.strong_induction_on generalizing j with
    | ind k ih =>
      by_cases h₀ : j < N / 3
      · rw [hrx _ h₀, hry _ h₀]
        exact ih (N - (j + s)) (by omega) (j + s) rfl (by omega)
      · exact ht j (by omega) hj
  have hh := he i (N - i) rfl (by omega)
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at hh

/-- Two positions and the suffix after the repeated prefix determine an exceptional word. -/
theorem repeated_card_le [Fintype α] (B : Finset (List α))
    (hB : ∀ z ∈ B, z.length = N ∧ Repeated z) :
    B.card ≤ N ^ 2 * Fintype.card α ^ (N - N / 3) := by
  classical
  have hl (z : B) : z.val.length = N := (hB z.val z.property).1
  choose a ha s hs hb hr using fun z : B ↦ repeat_forward (hB z.val z.property).2 (hl z)
  let g (z : B) : Fin N × Fin N × (Fin (N - N / 3) → α) :=
    (⟨a z, ha z⟩, ⟨s z, by have := hs z; have := hb z; omega⟩,
      fun k ↦ (z.val.rotate (a z))[N / 3 + k.val]'(by
        rw [List.length_rotate, hl]; have := k.isLt; omega))
  have hg : Function.Injective g := by
    intro x y he
    have hea : a x = a y := congrArg (fun v ↦ v.1.val) he
    have hes : s x = s y := congrArg (fun v ↦ v.2.1.val) he
    have het (i : ℕ) (hi : N / 3 ≤ i) (hn : i < N) :
        (x.val.rotate (a x))[i]? = (y.val.rotate (a y))[i]? := by
      have h := congrFun (congrArg (fun v ↦ v.2.2) he)
        (⟨i - N / 3, by omega⟩ : Fin (N - N / 3))
      have hx : N / 3 + (i - N / 3) < (x.val.rotate (a x)).length := by
        rw [List.length_rotate, hl]; omega
      have hy : N / 3 + (i - N / 3) < (y.val.rotate (a y)).length := by
        rw [List.length_rotate, hl]; omega
      change (x.val.rotate (a x))[N / 3 + (i - N / 3)]'hx =
        (y.val.rotate (a y))[N / 3 + (i - N / 3)]'hy at h
      rw [← Nat.add_sub_cancel' hi, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
      exact congrArg some h
    have hrot := reconstruct
      ((List.length_rotate _ _).trans (hl x)) ((List.length_rotate _ _).trans (hl y))
      (hs x) (hb x) (hr x) (by rw [hes]; exact hr y) het
    rw [hea] at hrot
    exact Subtype.ext (List.rotate_injective _ hrot)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, pow_two, mul_assoc] using
    Fintype.card_le_of_injective g hg

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
