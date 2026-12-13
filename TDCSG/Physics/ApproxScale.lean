/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodeLimit
public import TDCSG.Physics.ApproxPatch
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Ring

/-!
# Approximate recovery beyond the sharp burst threshold

For every arc of length `2 * m + 1 + a`, where `a ≤ m`, the complement
identifies the row. Triple matching has exactly `4 * a` mismatches among
`6 * m` phases. Consequently the decoded channel flips the phase with
probability `a / (3 * m)`, including in the presence of a reference.
-/

@[expose] public section

namespace TDCSG.Physics.Code.Scale

variable {m : ℕ}

/-- Initial segment of a block, truncated at its end. -/
def firstOffsets (m n : ℕ) : Finset (Fin m) := Finset.univ.filter (·.val < n)

private theorem firstOffsets_card (m n : ℕ) : (firstOffsets m n).card = min m n := by
  let f : Fin (min m n) ↪ Fin m := Fin.castLEEmb (min_le_left _ _)
  have he : firstOffsets m n = Finset.univ.map f := by
    ext i
    simp only [firstOffsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi => ⟨⟨i, lt_min i.isLt hi⟩, rfl⟩,
      fun ⟨j, hj⟩ => hj ▸ (lt_of_lt_of_le j.isLt (min_le_right m n))⟩
  simp [he]

/-- The arc starting at block `j`, offset `t`, with `a ≤ m` additional sites. -/
def wide (j : Fin 12) (t : Fin m) (a : ℕ) : Finset (Wire m) :=
  ({j} ×ˢ Finset.Ici t) ∪ ({j + 1} ×ˢ Finset.univ) ∪
    ({j + 1 + 1} ×ˢ firstOffsets m (t.val + a + 1)) ∪
    ({j + 1 + 1 + 1} ×ˢ firstOffsets m (t.val + a + 1 - m))

theorem mem_wide {j : Fin 12} {t : Fin m} {a : ℕ} {p : Wire m} :
    p ∈ wide j t a ↔
      (p.1 = j ∧ t ≤ p.2) ∨ p.1 = j + 1 ∨
      (p.1 = j + 1 + 1 ∧ p.2.val ≤ t.val + a) ∨
      (p.1 = j + 1 + 1 + 1 ∧ m + p.2.val ≤ t.val + a) := by
  simp only [wide, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, firstOffsets,
    Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, and_true, true_and, or_assoc]
  omega

theorem wide_card (j : Fin 12) (t : Fin m) {a : ℕ} (ha : a ≤ m) :
    (wide j t a).card = 2 * m + 1 + a := by
  obtain ⟨h₂, h₃, h₄⟩ := (by decide : ∀ i : Fin 12,
    i + 1 + 1 ≠ i ∧ i + 1 + 1 + 1 ≠ i ∧ i + 1 + 1 + 1 ≠ i + 1) j
  unfold wide
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · simp [firstOffsets_card, Fin.card_Ici]
    omega
  all_goals simp [Finset.disjoint_left, h₂, h₃, h₄]

private theorem visible : ∀ (j : Fin 12) (k : Fin 6), ∃ u : Fin 12,
    u ≠ j ∧ u ≠ j + 1 ∧ u ≠ j + 1 + 1 ∧ u ≠ j + 1 + 1 + 1 ∧ block u = k := by decide

/-- A representative of each of the six blocks survives at every offset. -/
theorem wide_unique [NeZero m] (j : Fin 12) (t : Fin m) (a : ℕ) :
    Function.Injective (table (wide j t a)).kept := by
  rintro ⟨b, r, q⟩ ⟨c, s, v⟩ he
  have hp (k : Fin m) : (b, q + carry r k) = (c, v + carry s k) := by
    apply six_necklace.separated
    funext l
    obtain ⟨u, h₀, h₁, h₂, h₃, hul⟩ := visible j l
    have hv : (u, k) ∉ wide j t a := by simp [mem_wide, h₀, h₁, h₂, h₃]
    have hh := congrFun he ⟨(u, k), hv⟩
    simp only [table, word, hul] at hh
    simpa only [shift, add_assoc, add_comm l] using hh
  have h0 := hp 0
  simp only [Prod.mk.injEq, carry, Fin.val_zero, add_zero, ite_false,
    not_le.mpr r.isLt, not_le.mpr s.isLt] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have step : ∀ x y : Fin m, x < y → carry x ≠ carry y := by
    intro x y hxy e
    let k : Fin m := ⟨m - y.val, by omega⟩
    have hx : ¬ m ≤ x.val + k.val := by dsimp [k]; omega
    have hy : m ≤ y.val + k.val := by dsimp [k]; omega
    have ht := congrFun e k
    simp [carry, hx, hy] at ht
  have hc : carry r = carry s := funext fun k =>
    add_left_cancel (congrArg Prod.snd (hp k))
  have hrs : r = s := le_antisymm (le_of_not_gt fun h => step s r h hc.symm)
    (le_of_not_gt fun h => step r s h hc)
  rw [hrs]

/-- Relabel the six starts by their triples in the first seed. -/
def triple (b : Bool) : Equiv.Perm (Fin 6) :=
  if b then ((Equiv.swap 0 3).trans (Equiv.swap 0 1)).trans (Equiv.swap 0 2) else Equiv.refl _

/-- Coarse starts whose matched triples have different fourth letters. -/
def exceptional : Finset (Fin 6) := {0, 1, 3, 5}

private theorem compare_four : ∀ q d : Fin 6, d ≤ 3 →
    (six false (triple false q + d) ≠ six true (triple true q + d) ↔
      q ∈ exceptional ∧ d = 3) := by decide

/-- The sample label records the initial coarse letter before triple matching. -/
def alignWide (j : Fin 12) (t : Fin m) (b : Bool) : Equiv.Perm (Phase m) :=
  Equiv.prodCongrRight fun r => (triple b).trans (Equiv.addRight (block j + carry r t)).symm

private theorem at_distance (j : Fin 12) (t r : Fin m) (q d : Fin 6) (p : Wire m)
    (hd : d ≤ 3) (hp : block p.1 + carry r p.2 = block j + carry r t + d) :
    (word false (alignWide j t false (r, q)) p ≠ word true (alignWide j t true (r, q)) p ↔
      q ∈ exceptional ∧ d = 3) := by
  have step (b : Bool) : word b (alignWide j t b (r, q)) p = six b (triple b q + d) := by
    have he : (alignWide j t b (r, q)).2 + (block j + carry r t) = triple b q :=
      (Equiv.addRight _).apply_symm_apply _
    change six b ((alignWide j t b (r, q)).2 + (block p.1 + carry r p.2)) = _
    rw [hp, ← add_assoc, he]
  rw [step, step, compare_four q d hd]

private theorem next_block : ∀ j, block (j + 1) = block j + 1 := by decide

private theorem within_four {j : Fin 12} {t : Fin m} {a : ℕ} (ha : a ≤ m)
    {p : Wire m} (hp : p ∈ wide j t a) (r : Fin m) :
    ∃ d : Fin 6, d ≤ 3 ∧ block p.1 + carry r p.2 = block j + carry r t + d ∧
      (d = 3 → m ≤ (r + t).val + a) := by
  rw [Fin.val_add_eq_ite]
  rcases mem_wide.mp hp with ⟨hj, ht⟩ | hj | ⟨hj, ht⟩ | ⟨hj, ht⟩ <;>
    simp only [hj, next_block, carry] <;> split_ifs <;>
    first
    | omega
    | (refine ⟨0, by decide, ?_, ?_⟩ <;> omega)
    | (refine ⟨1, by decide, ?_, ?_⟩ <;> omega)
    | (refine ⟨2, by decide, ?_, ?_⟩ <;> omega)
    | (refine ⟨3, by decide, ?_, ?_⟩ <;> omega)

private theorem fourth_site (j : Fin 12) (t r : Fin m) {a : ℕ} (ha : a ≤ m)
    (hb : m ≤ (r + t).val + a) :
    ∃ p ∈ wide j t a, block p.1 + carry r p.2 = block j + carry r t + 3 := by
  rw [Fin.val_add_eq_ite] at hb
  by_cases h : t.val + a < m
  · refine ⟨(j + 1 + 1, ⟨t.val + a, h⟩), mem_wide.mpr (.inr (.inr (.inl ⟨rfl, le_rfl⟩))), ?_⟩
    simp only [next_block, carry]
    split_ifs at * <;> omega
  · let k : Fin m := ⟨t.val + a - m, by omega⟩
    refine ⟨(j + 1 + 1 + 1, k), mem_wide.mpr (.inr (.inr (.inr ⟨rfl, ?_⟩))), ?_⟩
    · dsimp [k]
      omega
    simp only [next_block, carry, k]
    split_ifs at * <;> omega

/-- A fourth letter is visible exactly at the exceptional fine offsets.
It breaks four of the six coarse matches. -/
theorem miss_iff (j : Fin 12) (t r : Fin m) (q : Fin 6) {a : ℕ} (ha : a ≤ m) :
    (r, q) ∈ (table (wide j t a)).misses (alignWide j t) ↔
      m ≤ (r + t).val + a ∧ q ∈ exceptional := by
  simp only [Patch.misses, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    obtain ⟨d, hd, he, hx⟩ := within_four ha p.property r
    obtain ⟨hq, h₃⟩ := (at_distance j t r q d p.val hd he).mp hp
    exact ⟨hx h₃, hq⟩
  · rintro ⟨hb, hq⟩ h
    obtain ⟨p, hp, he⟩ := fourth_site j t r ha hb
    exact (at_distance j t r q 3 p le_rfl he).mpr ⟨hq, rfl⟩ (congrFun h ⟨p, hp⟩)

variable [NeZero m]

theorem miss_count (j : Fin 12) (t : Fin m) {a : ℕ} (ha : a ≤ m) :
    ((table (wide j t a)).misses (alignWide j t)).card = 4 * a := by
  let bad := Finset.univ \ firstOffsets m (m - a)
  have hbad : bad.card = a := by
    simp [bad, Finset.card_sdiff_of_subset, firstOffsets_card]
    omega
  let e := Equiv.addRight t
  have he : (table (wide j t a)).misses (alignWide j t) =
      (bad.map e.symm.toEmbedding) ×ˢ exceptional := by
    ext ⟨r, q⟩
    rw [miss_iff j t r q ha, Finset.mem_product]
    simp [bad, firstOffsets, e]
  rw [he, Finset.card_product, Finset.card_map, hbad, show exceptional.card = 4 by decide,
    mul_comm]

theorem wide_loss (j : Fin 12) (t : Fin m) {a : ℕ} (ha : a ≤ m) :
    (table (wide j t a)).loss (alignWide j t) = 2 * a / (3 * (m : ℝ)) := by
  rw [Patch.loss, miss_count j t ha]
  simp only [Phase, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The decoded output, including every entry across an arbitrary reference. -/
theorem wide_recover {A : Type*} (j : Fin 12) (t : Fin m) {a : ℕ} (ha : a ≤ m)
    (ρ : Bool × A → Bool × A → ℂ) (p q : Bool × A) :
    (table (wide j t a)).readout (alignWide j t)
        ((table (wide j t a)).transmit ρ p.2 q.2) p.1 q.1 =
      (1 - a / (3 * (m : ℂ))) * ρ p q + a / (3 * (m : ℂ)) * Patch.phaseFlip ρ p q := by
  rw [Patch.random_flip _ _ (wide_unique j t a), wide_loss j t ha]
  push_cast
  ring

open Filter Topology

/-- Fixed excess produces vanishing loss, uniformly in the choice of starts. -/
theorem wide_loss_tendsto (a : ℕ) (j : ℕ → Fin 12) (t : ∀ n : ℕ, Fin (n + 1)) :
    Tendsto (fun n => (table (wide (j n) (t n) a)).loss (alignWide (j n) (t n)))
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply (tendsto_const_nhds (x := 2 * (a : ℝ)) |>.div_atTop
    (h.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).congr'
  filter_upwards [eventually_ge_atTop a] with n hn
  exact (wide_loss _ _ (by omega : a ≤ n + 1)).symm

theorem wide_one (m : ℕ) [NeZero m] : wide 0 (lastOffset m) 1 = longer m := by
  ext ⟨u, k⟩
  simp only [mem_wide, longer, Finset.mem_insert, Prod.mk.injEq,
    arc, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ici,
    Finset.mem_univ, and_true, Finset.mem_Iic, lastOffset]
  rw [show ((0 : Fin 12) + 1 + 1 + 1) = 3 by decide]
  simp only [Fin.le_def]
  have hz : (0 : Fin m).val = 0 := rfl
  omega

private theorem no_constant : ∀ (c : Bool) (w u : Fin 6),
    six c (w + u) = six c (w + u + 1) →
    six c (w + u + 1) ≠ six c (w + u + 1 + 1) := by decide

omit [NeZero m] in
private theorem fine_le (j : Fin 12) (t : Fin m) (a : ℕ)
    {b c : Bool} {r s : Fin m} {q v : Fin 6}
    (he : (table (wide j t a)).lost (b, r, q) = (table (wide j t a)).lost (c, s, v)) :
    s ≤ r := by
  by_contra! h
  let k : Fin m := ⟨m - s.val, by omega⟩
  let l : Fin m := ⟨m - s.val - 1, by omega⟩
  have hrk : carry r k = 0 := ite_eq_right (by dsimp [k]; omega)
  have hrl : carry r l = 0 := ite_eq_right (by dsimp [l]; omega)
  have hsk : carry s k = 1 := ite_eq_left (by dsimp [k]; omega)
  have hsl : carry s l = 0 := ite_eq_right (by dsimp [l]; omega)
  have step (u : Fin 12) (hl : (u, l) ∈ wide j t a) (hk : (u, k) ∈ wide j t a) :
      six c (v + block u) = six c (v + block u + 1) := by
    have e₁ := congrFun he ⟨_, hl⟩
    have e₂ := congrFun he ⟨_, hk⟩
    simp only [table, word, hrk, hrl, hsk, hsl, add_zero, ← add_assoc] at e₁ e₂
    exact e₁.symm.trans e₂
  have e := step (j + 1) (by simp [mem_wide]) (by simp [mem_wide])
  have hkl : k.val = l.val + 1 := by dsimp [k, l]; omega
  by_cases ht : t ≤ l
  · have hk : t ≤ k := by omega
    have e' := step j (by simp [mem_wide, ht]) (by simp [mem_wide, hk])
    rw [next_block, ← add_assoc] at e
    exact no_constant c v _ e' e
  · have hk : k.val ≤ t.val + a := by omega
    have hl : l.val ≤ t.val + a := by omega
    have e' := step (j + 1 + 1) (mem_wide.mpr (.inr (.inr (.inl ⟨rfl, hl⟩))))
      (mem_wide.mpr (.inr (.inr (.inl ⟨rfl, hk⟩))))
    rw [next_block, ← add_assoc] at e'
    exact no_constant c v _ e e'

private theorem distinct : ∀ (b c : Bool) (q v : Fin 6),
    six b (triple b q) = six c (triple c v) →
    six b (triple b q + 1) = six c (triple c v + 1) →
    six b (triple b q + 1 + 1) = six c (triple c v + 1 + 1) → q = v := by decide

omit [NeZero m] in
/-- The lost pattern determines the aligned sample even without the logical bit. -/
theorem lost_label (j : Fin 12) (t : Fin m) (a : ℕ) (b c : Bool) (i k : Phase m)
    (he : (table (wide j t a)).lost (b, alignWide j t b i) =
      (table (wide j t a)).lost (c, alignWide j t c k)) : i = k := by
  obtain ⟨r, q⟩ := i
  obtain ⟨s, v⟩ := k
  have hrs : r = s := le_antisymm (fine_le j t a he.symm) (fine_le j t a he)
  subst s
  have step (b : Bool) (q : Fin 6) :
      (alignWide j t b (r, q)).2 + (block j + carry r t) = triple b q :=
    (Equiv.addRight _).apply_symm_apply _
  have point (u : Fin 12) (hu : (u, t) ∈ wide j t a) :
      six b ((alignWide j t b (r, q)).2 + (block u + carry r t)) =
      six c ((alignWide j t c (r, v)).2 + (block u + carry r t)) :=
    congrFun he ⟨_, hu⟩
  have e₀ := point j (by simp [mem_wide])
  have e₁ := point (j + 1) (by simp [mem_wide])
  have e₂ := point (j + 1 + 1) (by simp [mem_wide])
  simp only [next_block, add_right_comm _ (1 : Fin 6) (carry r t), ← add_assoc, step]
    at e₀ e₁ e₂
  exact Prod.ext rfl (distinct b c q v e₀ e₁ e₂)

/-- Every pair of sample permutations leaves at least four misses per excess wire. -/
theorem wide_minimal (j : Fin 12) (t : Fin m) {a : ℕ} (ha : a ≤ m)
    (τ : Bool → Equiv.Perm (Phase m)) :
    4 * a ≤ ((table (wide j t a)).misses τ).card := by
  rw [← miss_count j t ha]
  exact Patch.minimal_misses _ _ (lost_label j t a false true) τ

end TDCSG.Physics.Code.Scale
