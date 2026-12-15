/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenTransferData
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace TDCSG.Five.GoldenAdditions

open GoldenTransfer

/-- Occupied ports paired with their marker bits. -/
abbrev Key := Finset (Cyc × Bool)

/-- An occupied port cannot carry two colours. -/
def Valid (a : Key) : Prop :=
  ∀ p b c, (p, b) ∈ a → (p, c) ∈ a → b = c

/-- Up to k formerly vacant ports may become occupied. -/
def Adds (k : ℕ) (a b : Key) : Prop := a ⊆ b ∧ (b \ a).card ≤ k

/-- Stage-17 marker recomputed at each occupied offset. -/
def key (ports : Finset Cyc) (s : Snapshot) (x : Cyc) : Key :=
  (ports.filter fun p ↦ s.sites.contains (x + p)).image fun p ↦ (p, finiteMark 17 (x + p))

/-- A common reading is possible exactly when the colours agree and each
side can pay for the occupied ports seen only on the other side. -/
theorem collision_iff (k : ℕ) (a b : Key) :
    (∃ c, Valid c ∧ Adds k a c ∧ Adds k b c) ↔ Valid (a ∪ b) ∧
      max (a \ b).card (b \ a).card ≤ k := by
  constructor
  · rintro ⟨c, hc, ⟨ha, hka⟩, hb, hkb⟩
    have h := Finset.union_subset ha hb
    refine ⟨fun p i j hi hj ↦ hc p i j (h hi) (h hj), max_le ?_ ?_⟩
    · exact (Finset.card_le_card (Finset.sdiff_subset_sdiff ha (Finset.Subset.refl _))).trans hkb
    · exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hb (Finset.Subset.refl _))).trans hka
  · rintro ⟨hv, hk⟩
    obtain ⟨hl, hr⟩ := max_le_iff.mp hk
    refine ⟨a ∪ b, hv, ⟨Finset.subset_union_left, ?_⟩, Finset.subset_union_right, ?_⟩
    · rwa [Finset.union_sdiff_left]
    · rwa [Finset.union_sdiff_right]

/-- A deterministic rule with a uniform addition budget exists exactly up
to the first compatible pair with different Penrose decisions. -/
theorem decoder_iff (ports : Finset Cyc) (s : Snapshot) (centres : Finset Cyc) (k : ℕ) :
    (∃ decode : Key → Bool, ∀ x ∈ centres, ∀ c, Valid c → Adds k (key ports s x) c →
      decode c = target x) ↔
    ∀ x ∈ centres, ∀ y ∈ centres, target x ≠ target y →
      Valid (key ports s x ∪ key ports s y) →
      k < max (key ports s x \ key ports s y).card (key ports s y \ key ports s x).card := by
  classical
  constructor
  · rintro ⟨f, hf⟩ x hx y hy hne hv
    by_contra! hk
    obtain ⟨c, hc, ha, hb⟩ := (collision_iff k _ _).mpr ⟨hv, hk⟩
    exact hne ((hf x hx c hc ha).symm.trans (hf y hy c hc hb))
  · intro h
    refine ⟨fun c ↦ decide (∃ y ∈ centres, target y = true ∧ Adds k (key ports s y) c),
      fun x hx c hc ha ↦ ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, ht, hb⟩
      obtain ⟨hv, hk⟩ := (collision_iff k _ _).mp ⟨c, hc, ha, hb⟩
      by_contra hn
      exact (h x hx y hy (fun he ↦ hn (he.trans ht)) hv).not_ge hk
    · exact fun ht ↦ ⟨x, hx, ht, ha⟩

theorem key_valid (ports : Finset Cyc) (s : Snapshot) (x : Cyc) : Valid (key ports s x) := by
  intro p b c hb hc
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hb
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
  cases hq
  cases hr
  rfl

/-- At an old centre, increasing depth on the frozen phase adds precisely
the difference of the key sizes, provided all previous sites persist. -/
theorem persistence (ports : Finset Cyc) (s t : Snapshot) (x : Cyc)
    (h : ∀ p ∈ ports, s.sites.contains (x + p) → t.sites.contains (x + p)) :
    Adds ((key ports t x).card - (key ports s x).card) (key ports s x) (key ports t x) := by
  have hs : key ports s x ⊆ key ports t x := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h p hp hs⟩, rfl⟩
  exact ⟨hs, (Finset.card_sdiff_of_subset hs).le⟩

open Cyc

/-- Coefficient sum, evaluated at ζ = 1 modulo five. -/
def weight (x : Cyc) : ℤ := x.c0 + x.c1 + x.c2 + x.c3

/-- Residue of the Penrose coordinate (x + 1) / 2 in class one. -/
def phase (x : Cyc) : ℤ := ((weight x + 1) / 2) % 5

private def step (x : Cyc) := x.mulPhi - x

private theorem iter (n : ℕ) (v : Cyc) :
    weight (step^[n] v) % 5 = (2 ^ n * weight v) % 5 := by
  have aux (w : Cyc) : weight (step w) % 5 = (2 * weight w) % 5 := by
    simp only [step, weight, mulPhi, mulZeta, mulZetaInv, add_def, sub_def]
    omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', aux, Int.mul_emod, ih, ← Int.mul_emod, pow_succ', mul_assoc]

private def fits (n : ℕ) (h : Cyc) : Bool :=
  let fits (p : Cyc) := (exteriorCost p).any (· ≤ 2 * Nat.fib (n + 2))
  fits ((5 : ℤ) • right - h) || fits (h - (4 : ℤ) • right)

private def pre (q : Cyc) : Cyc := ⟨(q.c0 + 3) / 2, q.c1 / 2, q.c2 / 2, q.c3 / 2⟩

private theorem finiteMark_eq (n : ℕ) (q : Cyc) (hc : classOne q = true) :
    finiteMark n q = fits n (step^[n + 1] (pre q)) := by
  unfold finiteMark
  simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false,
    Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind]
  have aux (l : List Nat) (a : Cyc) :
      l.foldl (fun b _ ↦ b.mulPhi - b) a = step^[l.length] a := by
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]; rfl
  simp only [aux, List.length_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

/-- The two exterior weight tests exclude the three middle residues at stage 4n + 1. -/
theorem blind (n : ℕ) (x : Cyc) (hx : phase x = 1 ∨ phase x = 2 ∨ phase x = 3) :
    finiteMark (4 * n + 1) x = false := by
  by_cases hc : classOne x = true
  · rw [finiteMark_eq _ _ hc]
    have expo : (2 : ℤ) ^ (4 * n + 1 + 1) % 5 = 4 := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show 4 * (n + 1) + 1 + 1 = 4 * n + 1 + 1 + 4 by omega, pow_add, Int.mul_emod, ih]
        decide
    have hw : weight (pre x) = (weight x + 1) / 2 + 1 := by
      simp [classOne] at hc
      simp only [pre, weight]
      omega
    have h := iter (4 * n + 1 + 1) (pre x)
    rw [Int.mul_emod, expo, hw] at h
    unfold phase at hx
    generalize step^[4 * n + 1 + 1] (pre x) = z at *
    have hl : weight ((5 : ℤ) • right - z) % 5 ≠ 0 := by
      simp only [weight, right, smul_def, sub_def] at *
      omega
    have hr : weight (z - (4 : ℤ) • right) % 5 ≠ 0 := by
      simp only [weight, right, smul_def, sub_def] at *
      omega
    unfold weight at hl hr
    simp [fits, exteriorCost, hl, hr]
  · simp [finiteMark, hc]

/-- Even offsets have half-weight in zero or either adjacent residue. -/
def Allowed (p : Cyc) : Prop :=
  classOne (right + p) → (weight p / 2) % 5 = 0 ∨ (weight p / 2) % 5 = 1 ∨ (weight p / 2) % 5 = 4

/-- A residue-two centre sees no marker at any such offset. -/
theorem blind_at (n : ℕ) (x p : Cyc) (hx : classOne x) (h : phase x = 2) (hp : Allowed p) :
    finiteMark (4 * n + 1) (x + p) = false := by
  by_cases hc : classOne (x + p)
  · apply blind
    simp [classOne, add_def] at hc hx
    have ha := hp (by simp [classOne, right, add_def]; omega)
    simp only [phase, weight, add_def] at *
    omega
  · simp [finiteMark, hc]

/-- A positive centre of the frozen experiment. -/
def inside : Cyc := ⟨-1, 2, 2, 0⟩

/-- A negative centre with the same residue. -/
def outside : Cyc := ⟨-1, 0, 2, 2⟩

/-- The next exterior stage separates these centres on the central port. -/
theorem phase_change :
    target inside = true ∧ target outside = false ∧
    finiteMark 18 inside = true ∧ finiteMark 18 outside = false := by
  simp only [target, finiteMark, Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

/-- Once the negative row has acquired the positive row's old support,
every subsequent enlargement still contains both labelled keys. -/
theorem permanent_conflict (ports : Finset Cyc) (s t u : Snapshot)
    (hp : ∀ p ∈ ports, Allowed p)
    (hi : ∀ p ∈ ports, s.sites.contains (inside + p) → t.sites.contains (outside + p))
    (ho : ∀ p ∈ ports, s.sites.contains (outside + p) → t.sites.contains (outside + p))
    (hu : ∀ p ∈ ports, t.sites.contains (outside + p) → u.sites.contains (outside + p)) :
    key ports s inside ⊆ key ports u outside ∧ key ports s outside ⊆ key ports u outside ∧
    target inside ≠ target outside := by
  have h := (persistence ports t u outside hu).1
  refine ⟨Finset.Subset.trans ?_ h, Finset.Subset.trans (persistence ports s t outside ho).1 h, ?_⟩
  · intro v hv
    obtain ⟨p, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hx, hi p hx hs⟩, ?_⟩
    rw [blind_at 4 outside p (by decide) (by decide) (hp p hx),
      blind_at 4 inside p (by decide) (by decide) (hp p hx)]
  · simp [phase_change.1, phase_change.2.1]

/-- The exact packed readings agree on the whole blind class. -/
theorem blind_word (ports : Array Cyc) (s : Snapshot) (x : Cyc) (hx : classOne x)
    (h : phase x = 2) (hp : ∀ p ∈ ports, Allowed p)
    (hs : s.finiteMarks = s.sites.filter (finiteMark 17)) :
    word .finite s ports x = word .bare s ports x := by
  have aux (f g : ByteArray → Cyc → ByteArray)
      (he : ∀ p ∈ ports, ∀ a, f a p = g a p) (a : ByteArray) :
      ports.foldl f a = ports.foldl g a := by
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have hl : ∀ p ∈ ports.toList, ∀ a, f a p = g a p := by simpa using he
    generalize ports.toList = l at hl ⊢
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, hl x (by simp)]
      exact ih _ (fun p h ↦ hl p (by simp [h]))
  unfold word
  apply aux
  intro p hq a
  have hn : s.finiteMarks.contains (x + p) = false := by
    rw [hs, Bool.eq_false_iff, ne_eq, Std.HashSet.contains_iff_mem, Std.HashSet.mem_filter]
    have hb : finiteMark 17 (x + p) = false := blind_at 4 x p hx h (hp p hq)
    simp [hb]
  simp [hn]

end TDCSG.Five.GoldenAdditions
