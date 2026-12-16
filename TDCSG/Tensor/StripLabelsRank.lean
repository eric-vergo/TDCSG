/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripLabelsMenu

/-! # Exactly which binary terms have the same labelled flattening ranks? -/

@[expose] public noncomputable section

open TDCSG.Tiling

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels

open RankGaps Laminar.CrossingExample SeparatedMasks

variable {k m : ℕ}

/-- The labelled answers on every admissible physical half-plane. -/
def profile (z : Fin m × Site → ℂ) (w : Word m) (p : Admissible z) :=
  reading (term w) (physical z p)

theorem profile_iff {z : Fin m × Site → ℂ} {u v : Word m} :
    profile z u = profile z v ↔ ∀ w, Realizable z w → mismatches u w = mismatches v w := by
  constructor
  · rintro h w ⟨θ, t, b, hw⟩
    have he := congrFun h (⟨(θ, t), w, b, hw⟩ : Admissible z)
    change reading (term u) (above z θ t) = reading (term v) (above z θ t) at he
    rw [hw, (ranks _ _).2, (ranks _ _).2] at he
    exact pow_right_injective₀ (by decide : 0 < (4 : ℕ)) (by decide) he
  · intro h
    funext p
    obtain ⟨w, b, hw⟩ := p.property
    rw [profile, profile, physical, hw, (ranks _ _).2, (ranks _ _).2, h w ⟨_, _, _, hw⟩]

/-- First bit of pair number i. -/
def left (i : Fin k) : Fin (2 * k) := ⟨2 * i.val, by omega⟩

/-- Second bit of pair number i. -/
def right (i : Fin k) : Fin (2 * k) := ⟨2 * i.val + 1, by omega⟩

/-- A switched pair records its weight. An untouched pair distinguishes 01 from 10. -/
def digit (b a c : Bool) : Fin (if b then 3 else 4) :=
  ⟨if !b && !a && c then 3 else a.toNat + c.toNat, by cases b <;> cases a <;> cases c <;> decide⟩

/-- One digit per pair. -/
def record (s : Word k) (w : Word (2 * k)) (i : Fin k) :=
  digit (s i) (w (left i)) (w (right i))

/-- Pair weights as a ternary word. -/
def weight (w : Word (2 * k)) (i : Fin k) : Fin 3 :=
  ⟨(w (left i)).toNat + (w (right i)).toNat, by
    have := Bool.toNat_le (w (left i))
    have := Bool.toNat_le (w (right i))
    omega⟩

theorem partner_left {s : Word k} {i : Fin k} (hi : s i = true) :
    partner s (left i) = right i := by
  have he : (⟨(left i).val / 2, by omega⟩ : Fin k) = i := Fin.ext (by simp [left])
  rw [partner, he, ite_eq_left hi]
  apply Fin.ext
  simp [left, right]

theorem prefix_realized (hk : 2 ≤ k) (s : Word k) (n : Fin (2 * k + 1))
    (h : ∀ i : Fin k, s i = true → n.val ≠ 2 * i.val + 1) :
    Realizable (relabel s) (prefixWord n) := by
  rw [relabel_menu (by omega)]
  constructor
  · have he : prefixWord n = PatternSynthesis.row (m := 2 * k) ⟨n.val, by omega⟩ := by
      funext j
      simp [prefixWord, PatternSynthesis.row, show n.val ≤ j.val + 2 * k by omega]
    rw [he]
    exact OffLine.strip_row _ (by simp; omega)
  · intro j
    by_cases hj : s ⟨j.val / 2, by omega⟩ = true
    · have : n.val ≠ 2 * (j.val / 2) + 1 := h _ hj
      have hb := partner_block s j
      simp only [prefixWord, decide_eq_decide]
      omega
    · simp [partner, hj]

/-- Comparing two even prefix distances recovers the intervening weight. -/
theorem weight_step (w : Word (2 * k)) (i : Fin k) :
    (mismatches w (prefixWord (right i).succ) : ℤ) =
      mismatches w (prefixWord (left i).castSucc) + 2 - 2 * (weight w i).val := by
  have h := mismatches_prefix_step w (right i)
  rw [show (right i).castSucc = (left i).succ from rfl, mismatches_prefix_step w (left i)] at h
  simp only [weight, h]
  cases w (left i) <;> cases w (right i) <;> simp <;> omega

private theorem record_of_profile (hk : 2 ≤ k) {s : Word k} {u v : Word (2 * k)}
    (he : profile (relabel s) u = profile (relabel s) v) : record s u = record s v := by
  funext i
  have h := profile_iff.mp he
  have hl := h _ (prefix_realized hk s (left i).castSucc (by
    simp only [left, Fin.val_castSucc]; intros; omega))
  have hr := h _ (prefix_realized hk s (right i).succ (by
    simp only [right, Fin.val_succ]; intros; omega))
  have hu := weight_step u i
  rw [hl, hr, weight_step] at hu
  have hw : (weight u i).val = (weight v i).val := by omega
  have ha (hs : s i = false) : u (left i) = v (left i) := by
    have hm := h _ (prefix_realized hk s (left i).succ (by
      intro j hj
      have hne : i ≠ j := fun he ↦ by rw [← he, hs] at hj; contradiction
      simp only [Fin.val_succ, left]
      omega))
    have step := mismatches_prefix_step u (left i)
    rw [hl, hm, mismatches_prefix_step] at step
    split at step <;> split at step <;> simp_all
  exact (by decide : ∀ b a c d e : Bool, a.toNat + c.toNat = d.toNat + e.toNat →
    (b = false → a = d) → digit b a c = digit b d e) _ _ _ _ _ hw ha

private theorem mismatch_pairs (u w : Word (2 * k)) :
    mismatches u w = ∑ i : Fin k,
      ((if u (right i) ≠ w (right i) then 1 else 0) +
       (if u (left i) ≠ w (left i) then 1 else 0)) := by
  let f (j) := if u j ≠ w j then 1 else 0
  have he : mismatches u w = ∑ j, f j := by
    rw [mismatches, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [he, ← Equiv.sum_comp (consecutive k) f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  have hl : consecutive k (i, false) = left i := by
    apply Fin.ext
    change 0 + 2 * i.val = _
    simp [left]
  have hr : consecutive k (i, true) = right i := by
    apply Fin.ext
    change 1 + 2 * i.val = _
    simp [right, add_comm]
  rw [hl, hr]

/-- All labelled readings determine exactly one ternary digit per exchanged
pair and the two ordered bits of every other pair. -/
theorem record_iff (hk : 2 ≤ k) {s : Word k} {u v : Word (2 * k)} :
    profile (relabel s) u = profile (relabel s) v ↔ record s u = record s v := by
  refine ⟨record_of_profile hk, fun he ↦ profile_iff.mpr ?_⟩
  intro w hw
  obtain ⟨_, hp⟩ := (relabel_menu (by omega) s w).mp hw
  rw [mismatch_pairs, mismatch_pairs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha (hs : s i = true) : w (right i) = w (left i) := by
    rw [← partner_left hs, hp]
  exact (by decide : ∀ b a c d e x y : Bool, digit b a c = digit b d e →
    (b = true → y = x) →
    ((if c ≠ y then 1 else 0) + (if a ≠ x then 1 else 0)) =
      (if e ≠ y then 1 else 0) + (if d ≠ x then 1 else 0))
    (s i) (u (left i)) _ (v (left i)) _ _ _ (congrFun he i) ha

theorem weight_iff (hk : 2 ≤ k) {u v : Word (2 * k)} :
    profile (paired k) u = profile (paired k) v ↔ weight u = weight v := by
  rw [paired, record_iff hk]
  rfl

theorem record_surjective (s : Word k) : Function.Surjective (record s) := by
  intro x
  have hd : ∀ (b : Bool) (j : Fin (if b then 3 else 4)), ∃ a c, digit b a c = j := by
    intro b
    cases b <;> decide
  choose a c h using fun i ↦ hd (s i) (x i)
  let w : Word (2 * k) := fun j ↦
    if j.val % 2 = 0 then a ⟨j.val / 2, by omega⟩ else c ⟨j.val / 2, by omega⟩
  refine ⟨w, funext fun i ↦ ?_⟩
  have hl : w (left i) = a i := by simp [w, left]
  have hr : w (right i) = c i := by
    have he : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
    simp [w, right, he]
  rw [record, hl, hr, h]

/-- Rank profiles are in bijection with all independently chosen pair records. -/
theorem classes (hk : 2 ≤ k) (s : Word k) :
    Nat.card (Set.range (profile (relabel s))) = ∏ i, if s i then 3 else 4 := by
  choose g hg using record_surjective s
  let f := profile (relabel s) ∘ g
  have hf : Function.Injective f := by
    intro a b he
    simpa only [hg] using (record_iff hk).mp he
  have hr : Set.range f = Set.range (profile (relabel s)) := by
    refine Set.Subset.antisymm (Set.range_comp_subset_range _ _) ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨record s w, (record_iff hk).mpr (hg _)⟩
  rw [← hr, ← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_pi]
  simp

theorem paired_classes (hk : 2 ≤ k) :
    Nat.card (Set.range (profile (paired k))) = 3 ^ k := by
  simpa [paired] using classes hk (fun _ ↦ true)

/-- Even one exchange in both halves destroys full resolution at every read budget. -/
theorem relabel_read_iff (hk : 2 ≤ k) (s : Word k) (q : ℕ) :
    Resolves (relabel s) q ↔ (∀ i, s i = false) ∧ 2 * k ≤ q := by
  have he (h : ∀ i, s i = false) : relabel s = OffLine.placement (2 * k) := by
    ext1 x
    simp [relabel, exchange, partner, h]
  constructor
  · intro hr
    have hs (i) : s i = false := by
      obtain ⟨T, hT, ht⟩ := resolves_iff.mp hr
      by_contra! hn
      have h (j) : T j (right i) = T j (left i) := by
        rw [← partner_left (Bool.eq_true_of_not_eq_false hn)]
        exact ((relabel_menu (by omega) s _).mp (hT j)).2 _
      have : 0 < q := by
        by_contra! hq
        have hu : (fun _ ↦ false : Word (2 * k)) = fun _ ↦ true :=
          ht (funext fun j ↦ by have := j.isLt; omega)
        exact Bool.false_ne_true (congrFun hu (left i))
      have heq : right i = left i := ht.columns ⟨0, this⟩ (by simp [h])
      simp [left, right] at heq
    rw [he hs, strip_read_iff hk] at hr
    exact ⟨hs, hr⟩
  · rintro ⟨hs, hq⟩
    rw [he hs, strip_read_iff hk]
    exact hq

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels
