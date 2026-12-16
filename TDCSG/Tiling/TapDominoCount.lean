/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoZeros
import all TDCSG.Tiling.TapDominoCuts

/-! # Exact number of words on the forced arithmetic progression -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.PatternSynthesis TDCSG.Tiling.ArcGrid
open TDCSG.CriticalRadius.Sturmian

namespace TDCSG.Tiling.TapDomino

variable {m p q : ℕ}

/-- Number of cuts at the exceptional word for the shorter numerator. -/
def repeats (m p : ℕ) :=
  if p ∣ m then m / p else if p ∣ m + 1 then (m + 1) / p else 0

private theorem zero_count (hm : 0 < m) (hp : 0 < p) (hpq : p ≤ m)
    (hc : p.Coprime (2 * m + 1)) :
    (Finset.univ.filter (fun e : Fin m × Fin 2 ↦
      cutWord p (2 * m + 1) e = fun _ ↦ false)).card = repeats m p := by
  classical
  have he : (Finset.univ.filter (fun e : Fin m × Fin 2 ↦
      cutWord p (2 * m + 1) e = fun _ ↦ false)) =
      (Finset.univ.filter (ZeroAt p (m := m))).image (fun i ↦ (i, 0)) := by
    ext ⟨i, b⟩
    fin_cases b
    · simp [ZeroAt]
    · have hn : cutWord p (2 * m + 1) (i, 1) ≠ fun _ ↦ false := fun h ↦
        (by decide : true ≠ false) ((successor_true hp (by omega) (by omega) i).symm.trans
          (congrFun h i))
      change ((i, (1 : Fin 2)) ∈ _) ↔ _
      simp [hn]
  rw [he, Finset.card_image_of_injective _ (by intro i j h; exact congrArg Prod.fst h), repeats]
  split
  next h =>
    obtain ⟨d, hd⟩ := h
    have hd' : 0 < d := by by_contra! ha; simp [show d = 0 by omega] at hd; omega
    have hdm : d ≤ m := by simpa [hd] using Nat.mul_le_mul_right d hp
    have heq : Finset.univ.filter (ZeroAt p (m := m)) = Finset.Ici ⟨m - d, by omega⟩ := by
      ext i
      simp [zero_last hp hc hd, Fin.le_def]
    rw [heq, Fin.card_Ici, Nat.div_eq_of_eq_mul_right hp hd]
    dsimp
    omega
  next hn =>
    split
    next h =>
      obtain ⟨d, hd⟩ := h
      have hp' : 1 < p := by by_contra! hl; simp [show p = 1 by omega] at hn
      have hdm : d ≤ m := by
        have := Nat.mul_le_mul_right d (show 2 ≤ p from hp')
        rw [← hd, two_mul] at this
        omega
      have hd' : 0 < d := by by_contra! ha; simp [show d = 0 by omega] at hd
      have heq : Finset.univ.filter (ZeroAt p (m := m)) = Finset.Iic ⟨d - 1, by omega⟩ := by
        ext i
        simp [zero_first hp' hc hd, Fin.le_def]
        omega
      rw [heq, Fin.card_Iic, Nat.div_eq_of_eq_mul_right hp hd]
      dsimp
      omega
    next h =>
      have hz (i : Fin m) : ¬ ZeroAt p i := fun hi ↦ (zero_dvd hp hc hi).elim hn h
      simp [hz]

/-- On the even progression, the real phase language consists precisely of cut words. -/
theorem language_eq (hm : 0 < m) (hpq : p < q) (hq : 2 * m ≤ q) :
    language ((p : ℝ) / q) (fun i : Fin m ↦ 2 * i.val) =
      Finset.univ.image (cutWord (m := m) p q) := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨e, he⟩ := read_at_cut hm ((p : ℝ) / q) x (fun i ↦ 2 * i.val)
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, funext fun j ↦
      (eval_cut hpq hq e j).symm.trans ((he j).trans (hx j))⟩
  · intro h
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, eval_cut hpq hq e⟩

private theorem reflected_le (hm : 0 < m) (hp : 0 < p) (hpq : p < q) :
    (language ((p : ℝ) / q) (fun i : Fin m ↦ 2 * i.val)).card ≤
      (language ((↑(q - p : ℕ) : ℝ) / q) (fun i : Fin m ↦ 2 * i.val)).card := by
  classical
  let f (w : Word m) : Word m := fun i ↦ !(w i)
  have hf : Function.Injective f := fun w v he ↦ funext fun j ↦ by simpa [f] using congrFun he j
  rw [← Finset.card_image_of_injective _ hf]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  let T := fun _ : Fin (2 * m) ↦ v
  let t := fun j : Fin m ↦ 2 * j.val
  have hr : ArcTest.ReadsAt T ((p : ℝ) / q) t := fun _ ↦ (Finset.mem_filter.mp hv).2
  have h : GridReads (fun _ : Fin (2 * m) ↦ f v) (q - p) q t := by
    intro i
    obtain ⟨k, hk⟩ := (readsAt_iff_gridReads hpq).mp hr i
    exact ⟨⟨q - 1 - k.val, by omega⟩, fun j ↦
      (reflect hpq k (t j)).trans (congrArg Bool.not (hk j))⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (readsAt_iff_gridReads (by omega)).mpr h ⟨0, by omega⟩⟩

private theorem count_short (hm : 0 < m) (hp : 0 < p) (hpq : p ≤ m)
    (hc : p.Coprime (2 * m + 1)) :
    (language ((p : ℝ) / ↑(2 * m + 1 : ℕ)) (fun i : Fin m ↦ 2 * i.val)).card =
      2 * m - (repeats m p - 1) := by
  let f := cutWord (m := m) p (2 * m + 1)
  let z : Word m := fun _ ↦ false
  let S := Finset.univ.filter fun e ↦ f e = z
  let N := Finset.univ.filter fun e ↦ ¬ f e = z
  have hz : S.card = repeats m p := zero_count hm hp hpq hc
  have ht : S.card + N.card = 2 * m := by
    dsimp only [S, N]
    rw [Finset.card_filter_add_card_filter_not]
    simp [Nat.mul_comm]
  have hi : Set.InjOn f ↑N := by
    intro u hu v _ he
    by_contra h
    exact (Finset.mem_filter.mp hu).2 (funext (collision_zero hp (by omega) hc (by omega) h he))
  have he : (Finset.univ.image f).erase z = N.image f := by
    ext w
    simp [N]
    grind
  rw [language_eq hm (by omega) (by omega), ← hz]
  have hcard := congrArg Finset.card he
  rw [Finset.card_image_of_injOn hi] at hcard
  change (Finset.univ.image f).card = _
  by_cases h : z ∈ Finset.univ.image f
  · rw [Finset.card_erase_of_mem h] at hcard
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp h
    have hs : 0 < S.card := Finset.card_pos.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have him : 0 < (Finset.univ.image f).card := Finset.card_pos.mpr
      ⟨z, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem h] at hcard
    have hs : S.card = 0 := by
      by_contra hh
      obtain ⟨e, he⟩ := Finset.card_ne_zero.mp hh
      exact h (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
    omega

/-- The only possible loss on the canonical progression is repeated copies of
the zero word or its complement. This does not optimize shorter languages. -/
theorem count (hm : 0 < m) (hp : 0 < p) (hpq : p < 2 * m + 1)
    (hc : p.Coprime (2 * m + 1)) :
    (language ((p : ℝ) / ↑(2 * m + 1 : ℕ)) (fun i : Fin m ↦ 2 * i.val)).card =
      2 * m - (repeats m (min p (2 * m + 1 - p)) - 1) := by
  by_cases h : p ≤ m
  · rw [min_eq_left (by omega)]
    exact count_short hm hp h hc
  · rw [min_eq_right (by omega)]
    have he := (reflected_le hm hp hpq).antisymm (by
      simpa [Nat.sub_sub_self hpq.le] using reflected_le hm
        (by omega : 0 < 2 * m + 1 - p) (by omega : 2 * m + 1 - p < 2 * m + 1))
    rw [he]
    exact count_short hm (by omega) (by omega) ((Nat.coprime_self_sub_left hpq.le).mpr hc)

end TDCSG.Tiling.TapDomino
