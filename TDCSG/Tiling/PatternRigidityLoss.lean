/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternRigidityBasis

/-! # Exactly which erased sets disclose letter populations or coherences -/

@[expose] public noncomputable section

open scoped ComplexConjugate Matrix
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis
open TDCSG.Tiling.PatternCapacity

namespace TDCSG.Tiling.PatternRigidity

variable {m : ℕ}

variable {p : Fin 2} {z : Fin (m / 2) → ℂ} {s : Finset (Fin m)}

/-- The pairs of sites beginning at the selected cuts, with wraparound. -/
def band (p : Fin 2) (t : Fin m) : ℕ :=
  if t.val < p.val then m / 2 - 1 else (t.val - p.val) / 2

/-- The erasure meets at most one pair of sites. -/
def OneBand (p : Fin 2) (s : Finset (Fin m)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, band p x = band p y

/-- The erasure contains both sites of a pair. -/
def Missing (p : Fin 2) (s : Finset (Fin m)) : Prop :=
  ∃ i : Fin (m / 2), ∀ t, band p t = i.val → t ∈ s

private theorem band_lt (he : m % 2 = 0) (p : Fin 2) (t : Fin m) : band p t < m / 2 := by
  unfold band
  split <;> omega

theorem band_eq (he : m % 2 = 0) (p : Fin 2) (i : Fin (m / 2)) (t : Fin m) :
    band p t = i.val ↔ t = pos p i ∨ t = step (pos p i) := by
  by_cases h : 2 * i.val + p.val + 1 < m <;>
    simp only [Fin.ext_iff, band, step, pos, h, ite_true, ite_false] <;> split_ifs <;> omega

private theorem small_iff (he : m % 2 = 0) :
    OneBand p s ∧ ¬ Missing p s ↔ s.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · rintro ⟨ho, hn⟩ x hx y hy
    let i : Fin (m / 2) := ⟨band p y, band_lt he _ _⟩
    have eq := (band_eq he p i x).mp (ho x hx y hy)
    have eq' := (band_eq he p i y).mp rfl
    by_contra h
    apply hn
    refine ⟨i, fun t ht ↦ ?_⟩
    have e := (band_eq he p i t).mp ht
    grind
  · intro h
    refine ⟨fun x hx y hy ↦ congrArg _ (h x hx y hy), ?_⟩
    rintro ⟨i, hi⟩
    have e := congrArg Fin.val (h _ (hi _ ((band_eq he p i _).mpr (.inl rfl)))
      _ (hi _ ((band_eq he p i _).mpr (.inr rfl))))
    simp only [step] at e
    split at e <;> omega

/-- At the wraparound only, undo the bit flip on site zero. -/
private def orient (p : Fin 2) (t : Fin m) (c : Bool) : Bool := if t.val < p.val then !c else c

private theorem orient_inj (p : Fin 2) (t : Fin m) : Function.Injective (orient p t) := by
  intro a b
  unfold orient
  split <;> simp

private theorem pair_apply (p : Fin 2) (i : Fin (m / 2)) (b : Bool) (t : Fin m) :
    pair p i b t = orient p t (if band p t < i.val then !b else b) := by
  by_cases h : t.val < p.val
  · have h₁ : t.val < 2 * i.val + p.val := by omega
    have h₂ : ¬m / 2 - 1 < i.val := by omega
    simp [pair, cut, pos, band, orient, h, h₁, h₂]
  have h₁ : t.val < 2 * i.val + p.val ↔ (t.val - p.val) / 2 < i.val := by omega
  simp [pair, cut, pos, band, orient, h, h₁]

/-- Erased substring of one of the two words. -/
def lost (p : Fin 2) (s : Finset (Fin m)) (i : Fin (m / 2)) (a : Bool) : s → Bool :=
  (Distance.split s (pair p i a)).1

/-- Surviving substring of one of the two words. -/
def kept (p : Fin 2) (s : Finset (Fin m)) (i : Fin (m / 2)) (a : Bool) : {t // t ∉ s} → Bool :=
  (Distance.split s (pair p i a)).2

private theorem kept_inj (he : m % 2 = 0) (hn : ¬ Missing p s)
    {i j : Fin (m / 2)} {a b : Bool} (e : kept p s i a = kept p s j b) : i = j ∧ a = b := by
  unfold Missing at hn
  push Not at hn
  apply pair_inj (p := p)
  funext t
  obtain ⟨u, hu, hu'⟩ := hn ⟨band p t, band_lt he p t⟩
  have h : pair p i a u = pair p j b u := congrFun e ⟨u, hu'⟩
  rw [pair_apply, pair_apply, hu] at h
  rw [pair_apply, pair_apply, orient_inj p u h]

private theorem collision (hm : 4 ≤ m) (he : m % 2 = 0) (h : Missing p s) :
    ∃ i j : Fin (m / 2), ∃ b, i ≠ j ∧ kept p s i false = kept p s j b := by
  obtain ⟨i, hi⟩ := h
  by_cases h' : i.val + 1 < m / 2
  · let j : Fin (m / 2) := ⟨i.val + 1, h'⟩
    refine ⟨i, j, false, by simp [j, Fin.ext_iff], ?_⟩
    funext t
    have hn : band p t.val ≠ i.val := fun e ↦ t.property (hi _ e)
    change pair p i false t.val = pair p j false t.val
    rw [pair_apply, pair_apply]
    dsimp only [j]
    split_ifs <;> first | rfl | omega
  · let j : Fin (m / 2) := ⟨0, by omega⟩
    refine ⟨i, j, true, by simp only [j, ne_eq, Fin.ext_iff]; omega, ?_⟩
    funext t
    have hn : band p t.val ≠ i.val := fun e ↦ t.property (hi _ e)
    have hlt : band p t.val < i.val := by have := band_lt he p t.val; omega
    change pair p i false t.val = pair p j true t.val
    rw [pair_apply, pair_apply]
    simp [hlt, j]

private theorem branch_support (i : Fin (m / 2)) (e : s → Bool) (r : {t // t ∉ s} → Bool)
    (hr : branch (cat p z) s i e r ≠ 0) : ∃ a, lost p s i a = e ∧ kept p s i a = r := by
  unfold branch cat at hr
  split at hr
  · next h => exact ⟨false, Prod.mk.inj ((Distance.split s).eq_symm_apply.mp h.symm)⟩
  split at hr
  · next h => exact ⟨true, Prod.mk.inj ((Distance.split s).eq_symm_apply.mp h.symm)⟩
  contradiction

private theorem branch_lost (hs : s.Nonempty) (i : Fin (m / 2)) (a : Bool)
    (r : {t // t ∉ s} → Bool) : branch (cat p z) s i (lost p s i a) r =
      if r = kept p s i a then coeff (z i) a else 0 := by
  split
  · next h =>
      subst r
      simp [branch, lost, kept, cat_pair]
  next hn =>
    by_contra h
    obtain ⟨b, he, hr⟩ := branch_support i _ _ h
    obtain ⟨t, ht⟩ := hs
    have e : pair p i b t = pair p i a t := congrFun he ⟨t, ht⟩
    have eq : b = a := by
      unfold pair cut at e
      split at e <;> simpa using e
    exact hn (hr.symm.trans (by rw [eq]))

private theorem zero_branch (i : Fin (m / 2)) (e : s → Bool)
    (he : ¬ ∃ a, lost p s i a = e) : branch (cat p z) s i e = 0 := by
  funext r
  by_contra hn
  obtain ⟨a, ha, -⟩ := branch_support i _ _ hn
  exact he ⟨a, ha⟩

/-- Each nonempty loss fixes the mask within a letter. A survivor collision
therefore discloses a single phase-weighted entry without cancellation. -/
theorem gram_entry (hs : s.Nonempty) (i j : Fin (m / 2)) (a b : Bool) :
    unitGram (cat p z) s (lost p s i a) (lost p s j b) i j =
      if kept p s i a = kept p s j b then conj (coeff (z i) a) * coeff (z j) b else 0 := by
  simp only [unitGram, overlap, branch_lost hs, apply_ite (⇑(starRingEnd ℂ)), map_zero,
    ite_mul, zero_mul, Fintype.sum_ite_eq', mul_ite, mul_zero, eq_comm (a := kept p s j b)]

private theorem diag (hs : s.Nonempty) (hz : ∀ i, ‖z i‖ = 1)
    (i : Fin (m / 2)) (e : s → Bool) :
    unitGram (cat p z) s e e i i = if ∃ a, lost p s i a = e then 1 / 2 else 0 := by
  split
  · next h =>
      obtain ⟨a, rfl⟩ := h
      rw [gram_entry hs, ite_eq_left rfl, coeff_half (hz i)]
  next h => simp [unitGram, overlap, zero_branch i e h]

private theorem off_zero (he : m % 2 = 0) (hs : s.Nonempty) (hn : ¬ Missing p s)
    (i j : Fin (m / 2)) (e f : s → Bool) (h : ¬ (i = j ∧ e = f)) :
    unitGram (cat p z) s e f i j = 0 := by
  by_cases hi : ∃ a, lost p s i a = e
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ b, lost p s j b = f
    · obtain ⟨b, rfl⟩ := hj
      rw [gram_entry hs, ite_eq_right]
      intro eq
      obtain ⟨rfl, rfl⟩ := kept_inj he hn eq
      exact h ⟨rfl, rfl⟩
    simp [unitGram, overlap, zero_branch j f hj]
  simp [unitGram, overlap, zero_branch i e hi]

/-- The erased register sees a nonzero off-diagonal logical entry exactly
when some pair of sites has disappeared, in the complementary-pair basis. -/
theorem coherence_iff (hm : 4 ≤ m) (he : m % 2 = 0) (hs : s.Nonempty)
    (hz : ∀ i, ‖z i‖ = 1) :
    (∃ i j, i ≠ j ∧ ∃ e f, unitGram (cat p z) s e f i j ≠ 0) ↔ Missing p s := by
  constructor
  · rintro ⟨i, j, hij, e, f, h⟩
    by_contra hn
    exact h (off_zero he hs hn i j e f (mt And.left hij))
  · intro h
    obtain ⟨i, j, b, hij, e⟩ := collision hm he h
    refine ⟨i, j, hij, lost p s i false, lost p s j b, ?_⟩
    rw [gram_entry hs, ite_eq_left e]
    have hc (k : Fin (m / 2)) (a : Bool) : coeff (z k) a ≠ 0 := by
      intro h₀
      have e₀ := coeff_half (hz k) a
      norm_num [h₀] at e₀
    exact mul_ne_zero (by simp [hc]) (hc _ _)

private theorem lost_transfer (hs : s.Nonempty) (ho : OneBand p s)
    (i j : Fin (m / 2)) (a : Bool) : ∃ b, lost p s j b = lost p s i a := by
  obtain ⟨t, ht⟩ := hs
  let c := if band p t < i.val then !a else a
  refine ⟨if band p t < j.val then !c else c, ?_⟩
  funext u
  change pair p j _ u.val = pair p i a u.val
  rw [pair_apply, pair_apply, ho u.val u.property t ht]
  split <;> simp [c]

/-- Population distributions agree exactly on losses confined to one band. -/
theorem populations_iff (hm : 4 ≤ m) (he : m % 2 = 0) (hs : s.Nonempty)
    (hz : ∀ i, ‖z i‖ = 1) :
    (∀ e i j, unitGram (cat p z) s e e i i = unitGram (cat p z) s e e j j) ↔ OneBand p s := by
  constructor
  · intro h
    have le (x : Fin m) (hx : x ∈ s) (y : Fin m) (hy : y ∈ s) : band p x ≤ band p y := by
      by_contra! hn
      let i : Fin (m / 2) := ⟨0, by omega⟩
      let j : Fin (m / 2) := ⟨band p x, band_lt he p x⟩
      have h₀ : ¬ ∃ a, lost p s j a = lost p s i false := by
        rintro ⟨a, ha⟩
        have eq (t : Fin m) (ht : t ∈ s) : pair p j a t = pair p i false t :=
          congrFun ha ⟨t, ht⟩
        have ex := eq x hx
        have ey := eq y hy
        simp [pair_apply, orient_inj p x |>.eq_iff, orient_inj p y |>.eq_iff,
          i, j, hn] at ex ey
        cases a <;> contradiction
      have e := h (lost p s i false) i j
      have hi : ∃ a, lost p s i a = lost p s i false := ⟨false, rfl⟩
      rw [diag hs hz, diag hs hz, ite_eq_left hi, ite_eq_right h₀] at e
      norm_num at e
    exact fun x hx y hy ↦ le_antisymm (le x hx y hy) (le y hy x hx)
  · intro ho e i j
    have symm (i j : Fin (m / 2)) (h : ∃ a, lost p s i a = e) : ∃ b, lost p s j b = e := by
      obtain ⟨a, rfl⟩ := h
      exact lost_transfer hs ho i j a
    have h := Iff.intro (symm i j) (symm j i)
    simp only [diag hs hz, h]

/-- No loss of two or more sites works, even when its two-site marginals
agree on the logical basis states. -/
theorem cat_detects_iff (hm : 4 ≤ m) (he : m % 2 = 0) (hz : ∀ i, ‖z i‖ = 1) :
    Detects (cat p z) s ↔ s.card ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact iff_of_true (cat_isCode p hz).detects_empty (by simp)
  rw [detects_iff, ← small_iff (p := p) he]
  constructor
  · intro h
    refine ⟨(populations_iff hm he hs hz).mp ?_, ?_⟩
    · intro e i j
      obtain ⟨c, hc⟩ := h e e
      simp [hc]
    · intro hn
      obtain ⟨i, j, hij, e, f, hne⟩ := (coherence_iff hm he hs hz).mpr hn
      obtain ⟨c, hc⟩ := h e f
      exact hne ((hc i j).trans (ite_eq_right hij))
  · rintro ⟨ho, hn⟩ e f
    by_cases hef : e = f
    · subst f
      let k : Fin (m / 2) := ⟨0, by omega⟩
      refine ⟨unitGram (cat p z) s e e k k, fun i j ↦ ?_⟩
      split
      · next hij =>
          subst j
          exact (populations_iff hm he hs hz).mpr ho e i k
      next hij => exact off_zero he hs hn i j e e (mt And.left hij)
    exact ⟨0, fun i j ↦ by simp [off_zero (z := z) he hs hn i j e f (mt And.right hef)]⟩

end TDCSG.Tiling.PatternRigidity
