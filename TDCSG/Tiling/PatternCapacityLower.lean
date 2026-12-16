/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternCapacityBasic

/-! # Symmetric pairs on every second class and their exact erasure test -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.PatternCapacity

variable {m : ℕ}

/-- Two sites in each block, with the extra site in the final block at odd length. -/
def block (k : Fin m) : ℕ := min (k.val / 2) (m / 2 - 1)

/-- Consecutive chosen cuts are separated by a whole block. -/
def word (m : ℕ) (i : Fin (m / 2)) (b : Bool) := cut m (2 * i.val) b

/-- One normalized complementary pair for each chosen class. -/
def column (m : ℕ) (i : Fin (m / 2)) (w : Fin m → Bool) : ℂ :=
  if w = word m i false ∨ w = word m i true then uniform Bool else 0

/-- A loss meets at most one block and leaves each block represented. -/
def Safe (s : Finset (Fin m)) : Prop :=
  (∀ k ∈ s, ∀ l ∈ s, block k = block l) ∧
    ∀ i : Fin (m / 2), ∃ k ∉ s, block k = i.val

theorem word_apply (i : Fin (m / 2)) (b : Bool) (k : Fin m) :
    word m i b k = if block k < i.val then !b else b := by
  unfold word cut block
  split_ifs <;> first | rfl | omega

theorem word_injective {i j : Fin (m / 2)} {a b : Bool} (he : word m i a = word m j b) :
    i = j ∧ a = b := by
  let k : Fin m := ⟨m - 1, by have := i.isLt; omega⟩
  have hk := congrFun he k
  have ha : ¬ k.val < 2 * i.val := by dsimp [k]; omega
  have hb : ¬ k.val < 2 * j.val := by dsimp [k]; omega
  simp only [word, cut, ha, hb, ite_false] at hk
  subst b
  refine ⟨?_, rfl⟩
  have ht (l : Fin m) := congrFun he l
  have hi := ht ⟨2 * i.val, by omega⟩
  have hj := ht ⟨2 * j.val, by omega⟩
  simp only [word, cut, lt_self_iff_false, ite_false] at hi hj
  apply Fin.ext
  split at hi <;> split at hj <;> first | omega | cases a <;> contradiction

theorem word_mem (i : Fin (m / 2)) (b : Bool) : ∃ r, row r = word m i b := by
  let t : Fin m := ⟨2 * i.val, by omega⟩
  exact ⟨_, (cut_row t b).symm⟩

theorem supported (m : ℕ) : Supported (column m) := by
  intro i w hw
  unfold column at hw
  split at hw
  · next he =>
      rcases he with rfl | rfl <;> exact word_mem _ _
  · contradiction

theorem column_word (i j : Fin (m / 2)) (b : Bool) :
    column m i (word m j b) = if j = i then uniform Bool else 0 := by
  unfold column
  by_cases h : j = i
  · subst j
    cases b <;> simp
  · rw [ite_eq_right h, ite_eq_right]
    exact fun he ↦ he.elim (fun e ↦ h (word_injective e).1) (fun e ↦ h (word_injective e).1)

private theorem half : conj (uniform Bool) * uniform Bool = 1 / 2 := by
  have hu := uniform_normalized Bool
  norm_num at hu
  linear_combination hu / 2

theorem isCode (m : ℕ) : IsCode (column m) := by
  intro i j
  have hn : word m i false ≠ word m i true := fun e ↦ Bool.false_ne_true (word_injective e).2
  rw [overlap, ← Finset.sum_subset (Finset.subset_univ {word m i false, word m i true}),
    Finset.sum_pair hn]
  · simp only [column_word, ite_true]
    split
    · rw [half]
      ring
    · simp
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp [column, hw]

variable {s : Finset (Fin m)}

private abbrev lost (s : Finset (Fin m)) (i : Fin (m / 2)) (b : Bool) :=
  (Distance.split s (word m i b)).1

private abbrev kept (s : Finset (Fin m)) (i : Fin (m / 2)) (b : Bool) :=
  (Distance.split s (word m i b)).2

private theorem supported_branch (i : Fin (m / 2)) (e : s → Bool)
    (r : {k // k ∉ s} → Bool) (hr : branch (column m) s i e r ≠ 0) :
    ∃ a, lost s i a = e ∧ kept s i a = r := by
  have hw : (Distance.split s).symm (e, r) = word m i false ∨
      (Distance.split s).symm (e, r) = word m i true := by
    by_contra hn
    exact hr (ite_eq_right hn)
  rcases hw with h | h
  · exact ⟨false, Prod.mk.inj ((Distance.split s).eq_symm_apply.mp h.symm)⟩
  · exact ⟨true, Prod.mk.inj ((Distance.split s).eq_symm_apply.mp h.symm)⟩

private theorem branch_lost (hs : s.Nonempty) (i : Fin (m / 2)) (a : Bool)
    (r : {k // k ∉ s} → Bool) : branch (column m) s i (lost s i a) r =
      if r = kept s i a then uniform Bool else 0 := by
  split
  · next he =>
      subst r
      simp [branch, lost, kept, column_word]
  · next hn =>
      by_contra h
      obtain ⟨b, he, hr⟩ := supported_branch i _ _ h
      obtain ⟨k, hk⟩ := hs
      have hb : word m i b k = word m i a k := congrFun he ⟨k, hk⟩
      rw [word_apply, word_apply] at hb
      have he' : b = a := by split at hb <;> simpa using hb
      exact hn (hr.symm.trans (by rw [he']))

/-- A collision of surviving words contributes exactly one half in the corresponding
erased matrix entry. A nonempty loss determines the mask within each column. -/
theorem gram_entry (hs : s.Nonempty) (i j : Fin (m / 2)) (a b : Bool) :
    unitGram (column m) s ((Distance.split s (word m i a)).1)
        ((Distance.split s (word m j b)).1) i j =
      if (Distance.split s (word m i a)).2 = (Distance.split s (word m j b)).2
        then 1 / 2 else 0 := by
  change unitGram (column m) s (lost s i a) (lost s j b) i j =
    if kept s i a = kept s j b then 1 / 2 else 0
  simp only [unitGram, overlap, branch_lost hs, apply_ite (⇑(starRingEnd ℂ)),
    map_zero, ite_mul, zero_mul, Fintype.sum_ite_eq', mul_ite, mul_zero, half]
  simp only [eq_comm (a := kept s j b)]

private theorem zero_branch (i : Fin (m / 2)) (e : s → Bool)
    (he : ¬ ∃ a, lost s i a = e) :
    branch (column m) s i e = 0 := by
  funext r
  by_contra hn
  obtain ⟨a, ha, -⟩ := supported_branch i e r hn
  exact he ⟨a, ha⟩

private theorem Safe.kept_injective (h : Safe s) {i j : Fin (m / 2)} {a b : Bool}
    (he : kept s i a = kept s j b) : i = j ∧ a = b := by
  apply word_injective
  funext k
  have hm := i.isLt
  obtain ⟨l, hl, hkl⟩ := h.2 ⟨block k, by unfold block; omega⟩
  have hh : word m i a l = word m j b l := congrFun he ⟨l, hl⟩
  simpa only [word_apply, hkl] using hh

private theorem Safe.lost_eq (h : Safe s) (i : Fin (m / 2)) (e : s → Bool) :
    (∃ a, lost s i a = e) ↔ ∀ k l, e k = e l := by
  constructor
  · rintro ⟨a, rfl⟩ k l
    change word m i a k.val = word m i a l.val
    rw [word_apply, word_apply, h.1 _ k.property _ l.property]
  · intro he
    by_cases hs : s.Nonempty
    · obtain ⟨k, hk⟩ := hs
      refine ⟨if block k < i.val then !(e ⟨k, hk⟩) else e ⟨k, hk⟩, ?_⟩
      funext l
      change word m i _ l.val = _
      rw [word_apply, h.1 _ l.property _ hk, he ⟨k, hk⟩ l]
      split <;> simp
    · exact ⟨false, funext fun l ↦ (hs ⟨_, l.property⟩).elim⟩

/-- Known losses satisfying the block criterion admit a decoder on the survivors. -/
theorem Safe.recoverable (h : Safe s) (hm : 2 ≤ m) : Recoverable (column m) s := by
  have : NeZero (m / 2) := ⟨by omega⟩
  apply (isCode m).recoverable_iff.mpr
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (isCode m).detects_empty
  apply detects_iff.mpr
  intro e f
  refine ⟨if (∀ k l, e k = e l) ∧ e = f then 1 / 2 else 0, fun i j ↦ ?_⟩
  by_cases he : ∀ k l, e k = e l
  · by_cases hf : ∀ k l, f k = f l
    · obtain ⟨a, rfl⟩ := (h.lost_eq i e).mpr he
      obtain ⟨b, rfl⟩ := (h.lost_eq j f).mpr hf
      unfold lost
      rw [gram_entry hs]
      by_cases hk : kept s i a = kept s j b
      · obtain ⟨rfl, rfl⟩ := h.kept_injective hk
        simp only [ite_true]
        exact (ite_eq_left (And.intro he trivial)).symm
      change (if kept s i a = kept s j b then (1 : ℂ) / 2 else 0) = _
      rw [ite_eq_right hk]
      split_ifs with h₁ h₂
      · obtain ⟨_, h₃⟩ := h₂
        subst j
        obtain ⟨k, hk'⟩ := hs
        have hx : word m i a k = word m i b k := congrFun h₃ ⟨k, hk'⟩
        rw [word_apply, word_apply] at hx
        have hab : a = b := by split at hx <;> simpa using hx
        exact (hk (by rw [hab])).elim
      all_goals rfl
    have hef : e ≠ f := by rintro rfl; contradiction
    simp [unitGram, overlap, zero_branch j f (mt (h.lost_eq j f).mp hf), hef]
  rw [ite_eq_right (mt And.left he)]
  simp [unitGram, overlap, zero_branch i e (mt (h.lost_eq i e).mp he)]

theorem safe_singleton (t : Fin m) : Safe {t} := by
  refine ⟨by simp, fun i ↦ ?_⟩
  by_cases ht : t.val = 2 * i.val
  · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      omega
    · dsimp [block]
      omega
  · refine ⟨⟨2 * i.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      omega
    · dsimp [block]
      omega

theorem recoverable (hm : 2 ≤ m) (t : Fin m) : Recoverable (column m) {t} :=
  (safe_singleton t).recoverable hm

private theorem same_block (hm : 4 ≤ m) (h : Detects (column m) s) (k : Fin m) (hk : k ∈ s)
    (l : Fin m) (hl : l ∈ s) : block k ≤ block l := by
  by_contra! hn
  let i : Fin (m / 2) := ⟨0, by omega⟩
  let j : Fin (m / 2) := ⟨block k, by unfold block; omega⟩
  let e := lost s i false
  obtain ⟨c, hc⟩ := detects_iff.mp h e e
  have h₁ := hc i i
  have h₂ := hc j j
  have he : ¬ ∃ b, lost s j b = e := by
    rintro ⟨b, hb⟩
    have h₃ : word m j b k = word m i false k := congrFun hb ⟨k, hk⟩
    have h₄ : word m j b l = word m i false l := congrFun hb ⟨l, hl⟩
    simp [word_apply, i, j, hn] at h₃ h₄
    cases b <;> contradiction
  have hi : unitGram (column m) s e e i i = 1 / 2 := by
    simpa only [ite_true] using gram_entry (s := s) ⟨k, hk⟩ i i false false
  have hj : unitGram (column m) s e e j j = 0 := by
    simp [unitGram, overlap, zero_branch j e he]
  simp only [hi, ite_true] at h₁
  simp only [hj, ite_true] at h₂
  exact (by norm_num : (1 : ℂ) / 2 ≠ 0) (h₁.trans h₂.symm)

/-- Missing even one whole block makes two distinct logical letters collide
on the survivors, including when the missing block is the final one. -/
private theorem survivor (hm : 4 ≤ m) (h : Detects (column m) s) (i : Fin (m / 2)) :
    ∃ k ∉ s, block k = i.val := by
  by_contra! hn
  have hs : s.Nonempty := by
    by_contra he
    have hz := Finset.not_nonempty_iff_eq_empty.mp he
    exact hn ⟨2 * i.val, by omega⟩ (by simp [hz]) (by dsimp [block]; omega)
  suffices ∃ (j : Fin (m / 2)) (b : Bool), i ≠ j ∧ kept s i false = kept s j b by
    obtain ⟨j, b, hij, he⟩ := this
    obtain ⟨c, hc⟩ := detects_iff.mp h (lost s i false) (lost s j b)
    have hx := hc i j
    unfold lost at hx
    unfold kept at he
    rw [gram_entry hs, ite_eq_left he, ite_eq_right hij] at hx
    norm_num at hx
  by_cases hi : i.val + 1 < m / 2
  · let j : Fin (m / 2) := ⟨i.val + 1, hi⟩
    refine ⟨j, false, by simp [j, Fin.ext_iff], ?_⟩
    funext k
    change word m i false k.val = word m j false k.val
    have hne := hn k.val k.property
    rw [word_apply, word_apply]
    dsimp only [j]
    split_ifs <;> first | rfl | omega
  · let j : Fin (m / 2) := ⟨0, by omega⟩
    refine ⟨j, true, by simp only [j, ne_eq, Fin.ext_iff]; omega, ?_⟩
    funext k
    change word m i false k.val = word m j true k.val
    have hne := hn k.val k.property
    have hk : block k.val < i.val := by unfold block at *; omega
    simp [word_apply, hk, j]

/-- Exact geometry of all known erasures for a nontrivial instance of the encoder. -/
theorem recoverable_iff (hm : 4 ≤ m) (s : Finset (Fin m)) :
    Recoverable (column m) s ↔ Safe s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.recoverable (by omega)⟩
  have : NeZero (m / 2) := ⟨by omega⟩
  exact ⟨fun k hk l hl ↦ le_antisymm (same_block hm h.detects k hk l hl)
    (same_block hm h.detects l hl k hk), survivor hm h.detects⟩

end TDCSG.Tiling.PatternCapacity
