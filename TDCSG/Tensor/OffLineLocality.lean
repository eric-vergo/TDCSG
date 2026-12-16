/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.OffLineRank


/-! # Exclusion of repeated rows and shortcuts -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {z : Fin m × Site → ℂ}

namespace OffLine

open Walls.SwitchTable SwitchCode Physics.Code

variable {d : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

namespace Candidate

private theorem window {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x < y) (t : Fin m) (ht : ∀ j, j ≠ t → T x j = T y j)
    (s W : Finset (Fin (2 * m))) (hs : s = Finset.Ico x y ∨ s = (Finset.Ico x y)ᶜ)
    (hw : W ⊆ s) (hd : ∀ i ∈ W, ∀ j ∈ W, i < j → mate e i = j → False) :
    2 * W.card ≤ s.card + 1 := by
  let f := mate e
  have hf := mate_involutive e
  have dis : Disjoint W (W.image f) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, hjw, rfl⟩ := Finset.mem_image.mp hj
    rcases (mate_ne (e := e) j).lt_or_gt with h' | h'
    · exact hd _ hi _ hjw h' (hf _)
    · exact hd _ hjw _ hi h' rfl
  let u := (W.image f) \ s
  have same (i) (hi : i ∈ u) : (e.symm i).1 = t := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective a
    simp only [f, mate_apply, e.symm_apply_apply] at h₂ ⊢
    by_contra hn
    apply (show T x j ≠ T y j from ?_) (ht _ hn)
    rw [H.changes h _ b]
    replace ha := hw ha
    rcases hs with rfl | rfl <;> simp_all only [Finset.mem_compl] <;> tauto
  have hu : u.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have he := (same i hi).trans (same j hj).symm
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨l, c⟩, rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply] at he
    subst l
    by_cases hb : b = c
    · rw [hb]
    have h₁ := (Finset.mem_sdiff.mp hi).1
    have h₂ := (Finset.mem_sdiff.mp hj).2
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp h₁
    have hm : mate e (e (a, b)) = i := by rw [← hi']; exact hf i
    rw [mate_apply, (by decide : ∀ b c : Bool, b ≠ c → (!b) = c) _ _ hb] at hm
    exact (h₂ (hm.symm ▸ hw hi)).elim
  have hsub : W ∪ W.image f ⊆ s ∪ u := by
    intro i hi
    rcases Finset.mem_union.mp hi with h' | h'
    · exact Finset.mem_union_left _ (hw h')
    · by_cases hi : i ∈ s
      · exact Finset.mem_union_left _ hi
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h', hi⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ hf.injective] at hh
  omega

private theorem first {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x < y) (hy : y.val ≤ d) (t : Fin m) (ht : ∀ j, j ≠ t → T x j = T y j) :
    y.val = x.val + 1 := by
  have hk := H.large
  have hm := H.width
  have hs := H.short
  let a : Fin (2 * m) := ⟨min (x.val + k) y.val, by omega⟩
  have h₁ := H.window h t ht _ (Finset.Ico x a) (.inl rfl)
    (by intro i hi; simp only [Finset.mem_Ico, a, Fin.lt_def, Fin.le_def] at *; omega)
    (by
      intro i hi j hj hij he
      have := H.spacing he hij
      simp only [Finset.mem_Ico, a, Fin.lt_def, Fin.le_def] at hi hj
      omega)
  rw [Fin.card_Ico, Fin.card_Ico] at h₁
  simp only [a] at h₁
  by_contra hn
  have hx : x.val + 2 * k ≤ y.val + 1 := by omega
  let u : Fin (2 * m) := ⟨min x.val (k - 1), by omega⟩
  let v : Fin (2 * m) := ⟨max y.val (d + u.val + 1 - k), by
    simp only [u]
    omega⟩
  have huv : u ≤ x ∧ y ≤ v ∧ v.val ≤ d ∧ d + u.val < v.val + k := by
    simp only [u, v, Fin.le_def]
    omega
  let W := Finset.Iio u ∪ Finset.Ici v
  have h₂ := H.window h t ht _ W (.inr rfl)
    (by
      intro i hi
      simp only [W, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_compl,
        Finset.mem_Ico] at hi ⊢
      omega)
    (by
      intro i hi j hj hij he
      have := H.spacing he hij
      simp only [W, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici] at hi hj
      omega)
  have dis : Disjoint (Finset.Iio u) (Finset.Ici v) := by
    simp only [Finset.disjoint_left, Finset.mem_Iio, Finset.mem_Ici]
    intros
    omega
  unfold W at h₂
  rw [Finset.card_union_of_disjoint dis, Fin.card_Iio, Fin.card_Ici,
    Finset.card_compl, Fintype.card_fin, Fin.card_Ico] at h₂
  simp only [u, v] at h₂
  omega

private theorem first_inj {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x < y) (hy : y.val ≤ d) : T x ≠ T y := by
  intro he
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  have hv := H.first h hy t (by simp [he])
  have hh := ((H.walk _ t b).mp rfl).2
  have hn : next (e (t, b)) = y := by
    apply Fin.ext
    simp only [next]
    split <;> simp only <;> omega
  exact hh (by rw [hn, he])

private theorem atMost {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x < y) (t : Fin m) (ht : ∀ j, j ≠ t → T x j = T y j)
    (i : Fin (2 * m)) (hi : ¬(i ∈ Finset.Ico x y ↔ mate e i ∈ Finset.Ico x y)) :
    (e.symm i).1 = t := by
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective i
  rw [mate_apply] at hi
  rw [e.symm_apply_apply]
  exact by_contra fun hn ↦ (H.changes h _ _).mpr hi (ht _ hn)

private theorem different (H : Candidate T e V d) {i j : Fin (2 * m)} (hi : d ≤ i.val)
    (hj : d ≤ j.val) (h : i ≠ j) : (e.symm i).1 ≠ (e.symm j).1 := by
  have h₁ := H.end_mate i hi
  have := H.large
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨l, c⟩, rfl⟩ := e.surjective j
  simp only [e.symm_apply_apply] at *
  rintro rfl
  have hbc : b ≠ c := by intro he; subst b; contradiction
  rw [mate_apply, (by decide : ∀ b c : Bool, b ≠ c → (!b) = c) _ _ hbc] at h₁
  omega

private theorem wrap {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x < y) (hx : x.val ≤ d) (hy : d < y.val)
    (t : Fin m) (ht : ∀ j, j ≠ t → T x j = T y j) :
    y.val = x.val + 1 ∨ x.val = 0 ∧ y.val + 1 = 2 * m := by
  have hs := H.short
  have hm := H.width
  have hk := H.large
  let p : Fin (2 * m) := ⟨d, by omega⟩
  let q : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hp : p.val = d := rfl
  have hq : q.val = 2 * m - 1 := rfl
  have h₀ := H.atMost h t ht
  have he (i : Fin (2 * m)) (hi : d ≤ i.val) := H.end_mate i hi
  have unchanged (j : Fin m) (hj : j ≠ t) (a : Bool) :
      e (j, a) ∈ Finset.Ico x y ↔ e (j, !a) ∈ Finset.Ico x y := by
    by_contra hn
    exact (H.changes h j a).mpr hn (ht j hj)
  by_cases hpx : x ≤ mate e p
  · have hall (i : Fin (2 * m)) (hi : d ≤ i.val) : x ≤ mate e i := by
      rcases eq_or_lt_of_le (show p ≤ i by omega) with rfl | h'
      · exact hpx
      exact hpx.trans (H.end_order hp.ge h').le
    have last (i : Fin (2 * m)) (hi : y ≤ i) : (e.symm i).1 = t := by
      have := hall i (by omega)
      have := he i (by omega)
      apply h₀
      simp only [Finset.mem_Ico]
      omega
    have hye : y = q := by
      by_contra hn
      exact H.different (by omega) (by omega) hn ((last y le_rfl).trans (last q (by omega)).symm)
    refine .inr ⟨?_, by omega⟩
    let o : Fin (2 * m) := ⟨0, by omega⟩
    have ho : o.val = 0 := rfl
    by_contra hn
    apply H.first_inj (show o < x by omega) hx
    funext j
    by_contra hne
    have hne' := (H.changes (show o < x by omega) j false).mp hne
    have out (a) (ha : d ≤ (e (j, a)).val) : False := by
      have h₁ := hall _ ha
      rw [mate_apply] at h₁
      simp only [Finset.mem_Ico] at hne'
      cases a <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega
    have hj : j ≠ t := by
      obtain ⟨⟨l, b⟩, hq'⟩ := e.surjective q
      have heq := last q (by omega)
      rw [← hq', e.symm_apply_apply] at heq
      intro hj
      have he' : j = l := hj.trans heq.symm
      exact out b (by rw [he', hq']; omega)
    have hf := lt_of_not_ge (out false)
    have hg := lt_of_not_ge (out true)
    have h' := unchanged j hj false
    simp only [Finset.mem_Ico, Bool.not_false] at hne' h'
    omega
  · have hp' : (e.symm p).1 = t := by
      apply h₀
      simp only [Finset.mem_Ico]
      omega
    have hqx : mate e q < x := by
      by_contra hn
      have := he q (by omega)
      apply H.different (i := p) (j := q) (by omega) (by omega) (by omega)
      exact hp'.trans (h₀ q (by simp only [Finset.mem_Ico]; omega)).symm
    have hall (i : Fin (2 * m)) (hi : d ≤ i.val) : mate e i < x := by
      rcases eq_or_lt_of_le (show i ≤ q by omega) with rfl | h'
      · exact hqx
      exact (H.end_order hi h').trans hqx
    have hye : y.val = d + 1 := by
      by_contra hn
      let i : Fin (2 * m) := ⟨d + 1, by omega⟩
      have hi : i.val = d + 1 := rfl
      have := hall i (by omega)
      apply H.different (i := p) (j := i) (by omega) (by omega) (by omega)
      exact hp'.trans (h₀ i (by simp only [Finset.mem_Ico]; omega)).symm
    left
    by_contra hn
    apply H.first_inj (show x < p by omega) hp.le
    funext j
    by_contra hne
    have hne' := (H.changes (show x < p by omega) j false).mp hne
    have out (a) (ha : d ≤ (e (j, a)).val) : False := by
      have h₁ := hall _ ha
      rw [mate_apply] at h₁
      simp only [Finset.mem_Ico] at hne'
      cases a <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega
    have hj : j ≠ t := by
      obtain ⟨⟨l, b⟩, hp''⟩ := e.surjective p
      rw [← hp'', e.symm_apply_apply] at hp'
      intro hj
      have he' : j = l := hj.trans hp'.symm
      exact out b (by rw [he', hp''])
    have hf := lt_of_not_ge (out false)
    have hg := lt_of_not_ge (out true)
    have h' := unchanged j hj false
    simp only [Finset.mem_Ico, Bool.not_false] at hne' h'
    omega

private theorem neighbors {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x < y) (t : Fin m) (ht : ∀ j, j ≠ t → T x j = T y j) :
    next x = y ∨ next y = x := by
  suffices y.val = x.val + 1 ∨ x.val = 0 ∧ y.val + 1 = 2 * m by
    rcases this with he | he
    · exact .inl (Fin.ext (by simp [next, ← he, y.isLt]))
    · exact .inr (Fin.ext (by simp [next, he]))
  by_cases hy : y.val ≤ d
  · exact .inl (H.first h hy t ht)
  by_cases hx : x.val ≤ d
  · exact H.wrap h hx (by omega) t ht
  left
  by_contra hn
  let i : Fin (2 * m) := ⟨x.val + 1, by omega⟩
  have hi : i.val = x.val + 1 := rfl
  have same (j : Fin (2 * m)) (hj : x ≤ j) (hj' : j < y) : (e.symm j).1 = t := by
    have := H.end_mate j (by omega)
    apply H.atMost h t ht
    simp only [Finset.mem_Ico]
    omega
  exact H.different (by omega) (by omega) (by omega)
    ((same x le_rfl h).trans (same i (by omega) (by omega)).symm)

theorem near {x y : Fin (2 * m)} (H : Candidate T e V d)
    (h : x ≠ y) (t : Fin m) (ht : ∀ j, j ≠ t → T x j = T y j) :
    next x = y ∨ next y = x := by
  rcases h.lt_or_gt with h | h
  · exact H.neighbors h t ht
  · exact (H.neighbors h t (fun j hj ↦ (ht j hj).symm)).symm

theorem local_bit (H : Candidate T e V d) (t : Fin m) : Local T t :=
  fun x y hx ↦ H.near (fun h ↦ hx (by rw [h])) t

theorem injective (H : Candidate T e V d) : Function.Injective T := by
  have hm := H.width
  have hk := H.large
  have ne (x : Fin (2 * m)) : T x ≠ T (next x) := by
    obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
    exact fun h ↦ ((H.walk _ t b).mp rfl).2 (congrFun h t)
  intro x y he
  by_contra hn
  rcases H.near hn ⟨0, by omega⟩ (fun _ _ ↦ congrFun he _) with h | h
  · exact ne x (by rw [h, he])
  · exact ne y (by rw [h, he])

end Candidate

end OffLine

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
