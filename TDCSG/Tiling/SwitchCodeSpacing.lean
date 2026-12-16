/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeReduction

/-! # Tight intervals of a switch code -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

open TDCSG.Tensor.CrossingPower.CutSynthesis

/-- A candidate to violate the bound, after removal of fixed sites. -/
structure Short (T : Fin (2 * m) → Word m) (e : Fin m × Bool ≃ Fin (2 * m))
    (V : Fin k → Word m → ℂ) : Prop where
  directed : Directed T e
  supported : Supported T V
  active : Active V
  detects : ∀ t, Detects V {t}
  large : 3 ≤ k
  short : m < 2 * k

namespace Short

/-- The actual words visited in an interval contribute at most one row each,
regardless of how many times they occur. -/
private theorem side_rank (H : Short T e V) (s : Finset (Fin (2 * m))) (t : Fin m) (b : Bool)
    (he : ∀ x, x ∈ s ↔ T x t = b) :
    k ≤ s.card ∧ (s.card = k → LinearIndependent ℂ fun x : s ↦ amp T V x.val) := by
  obtain ⟨c, hn, hc⟩ := H.active.side (H.detects t) b
  let u := s.image T
  let A : Matrix (Fin k) u ℂ := Matrix.of fun i w ↦ conj (V i w.val)
  let B : Matrix u (Fin k) ℂ := Matrix.of fun w i ↦ V i w.val
  have hform : A * B = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ← hc]
    change (∑ w : u, conj (V i w.val) * V j w.val) = _
    rw [← Finset.sum_subtype u (p := fun w ↦ w ∈ u) (fun _ ↦ Iff.rfl)
      (fun w ↦ conj (V i w) * V j w)]
    apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
    · intro w hw
      by_cases hw' : V j w = 0
      · simp [hw']
      obtain ⟨x, rfl⟩ := H.supported _ _ hw'
      have hx : T x t ≠ b := fun h ↦ (Finset.mem_sdiff.mp hw).2
        (Finset.mem_image_of_mem T ((he x).mpr h))
      rw [ite_eq_right hx]
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      rw [ite_eq_left ((he x).mp hx)]
  have hr := Matrix.rank_mul_le_right A B
  rw [hform, Matrix.rank_diagonal] at hr
  simp only [hn, ne_eq, not_false_eq_true, Fintype.card_subtype_true, Fintype.card_fin] at hr
  have hu := B.rank_le_card_height
  rw [Fintype.card_coe] at hu
  have hle : u.card ≤ s.card := Finset.card_image_le
  refine ⟨by omega, fun hs ↦ ?_⟩
  have hb : LinearIndependent ℂ B.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row]
    omega
  have hinj : Set.InjOn T ↑s := Finset.card_image_iff.mp (show u.card = s.card by omega)
  let f := fun x : s ↦ (⟨T x.val, Finset.mem_image_of_mem T x.property⟩ : u)
  exact hb.comp f fun x y h ↦ Subtype.ext (hinj x.property y.property (congrArg Subtype.val h))

variable [NeZero m]

/-- A pair of switches in linear order is at least `k` apart. At equality
the rows just after the first up to and including the second are independent. -/
theorem interval (H : Short T e V) (t : Fin m) (b : Bool)
    (h : e (t, b) < e (t, !b)) :
    (e (t, b)).val + k ≤ (e (t, !b)).val ∧
      ((e (t, b)).val + k = (e (t, !b)).val →
        LinearIndependent ℂ fun x : ↥(Finset.Ioc (e (t, b)) (e (t, !b))) ↦ amp T V x.val) := by
  have he (x) : x ∈ Finset.Ioc (e (t, b)) (e (t, !b)) ↔ T x t = !b := by
    have hi := before H.directed t b
    have hm := NeZero.pos m
    rw [H.directed.eq_walk hm] at hi
    rw [H.directed.eq_walk hm, Finset.mem_Ioc]
    cases b <;> simp [walk] at h hi ⊢ <;> grind
  obtain ⟨hs, ht⟩ := H.side_rank _ t (!b) he
  rw [Fin.card_Ioc] at hs ht
  exact ⟨by omega, fun h' ↦ ht (by omega)⟩

theorem gap (H : Short T e V) (t : Fin m) (b : Bool) :
    (e (t, b)).val + k ≤ (e (t, !b)).val ∨ (e (t, !b)).val + k ≤ (e (t, b)).val := by
  have hn : e (t, b) ≠ e (t, !b) := e.injective.ne (by simp)
  rcases hn.lt_or_gt with h | h
  · exact .inl (H.interval t b h).1
  · rw [← Bool.not_not b] at h
    simpa using Or.inr (a := (e (t, b)).val + k ≤ (e (t, !b)).val)
      (H.interval t (!b) (by simpa using h)).1

theorem next_eq (x : Fin (2 * m)) : next x = x + 1 := by
  have hm := NeZero.pos m
  have h1 : (1 : Fin (2 * m)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  rw [Fin.val_add_eq_ite, h1]
  unfold next
  split <;> dsimp only <;> split <;> omega

/-- Read the very same code starting at a different row. -/
theorem rotate (H : Short T e V) (x : Fin (2 * m)) :
    Short (fun y ↦ T (x + y)) (e.trans (Equiv.addLeft x).symm) V := by
  refine ⟨?_, ?_, H.active, H.detects, H.large, H.short⟩
  · intro i j b
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    change e (j, b) = x + i ↔ _
    rw [H.directed, next_eq, next_eq, add_assoc]
  · intro i w hw
    obtain ⟨y, rfl⟩ := H.supported _ _ hw
    exact ⟨y - x, by simp⟩

/-- The first `l` switches contain exactly one occurrence of `t` iff
the endpoints differ there. -/
theorem crosses (H : Short T e V) {l : Fin (2 * m)} (t : Fin m) (b : Bool)
    (hx : e (t, b) < l) :
    T 0 t ≠ T l t ↔ l ≤ e (t, !b) := by
  rw [H.directed.eq_walk (NeZero.pos m) 0, H.directed.eq_walk (NeZero.pos m) l]
  have h₀ : (⟨0, by omega⟩ : Fin (2 * m)) = 0 := rfl
  cases b <;> cases hv : T 0 t <;> simp [walk, h₀, hv, hx]

private theorem unpaired (H : Short T e V) {l : Fin (2 * m)} (i : ℕ)
    (hi : i < l.val) (hleft : i < k) (hright : l.val ≤ i + k) :
    ∃ (t : Fin m) (b : Bool), (e (t, b)).val = i ∧ T 0 t ≠ T l t := by
  let x : Fin (2 * m) := ⟨i, by omega⟩
  obtain ⟨⟨t, b⟩, h⟩ := e.surjective x
  have hx : (e (t, b)).val = i := congrArg Fin.val h
  refine ⟨t, b, hx, (H.crosses t b (by omega : e (t, b) < l)).mpr ?_⟩
  have := H.gap t b
  omega

theorem different (H : Short T e V) (l : Fin (2 * m)) (hl : l ≠ 0)
    (hu : l.val ≤ m) : T 0 ≠ T l := by
  have : 0 < l.val := Fin.pos_iff_ne_zero.mpr hl
  have := H.large
  have := H.short
  obtain ⟨t, _, _, ht⟩ := H.unpaired (l := l) (min (k - 1) (l.val - 1))
    (by omega) (by omega) (by omega)
  exact fun h ↦ ht (congrFun h t)

/-- A shorter arc of length at least two with only one bit changed must
be exactly half of the cycle. Its central switch changes that bit. -/
theorem middle (H : Short T e V) (l : Fin (2 * m)) (hl : 2 ≤ l.val)
    (hu : l.val ≤ m) (t : Fin m) (he : ∀ j, j ≠ t → T 0 j = T l j) :
    l.val = m ∧ m + 1 = 2 * k ∧ ∃ b, (e (t, b)).val + 1 = k := by
  have := H.large
  have := H.short
  let i := min (k - 1) (l.val - 1)
  have hi : 0 < i ∧ i < l.val ∧ i < k ∧ l.val ≤ i + k := by unfold i; omega
  obtain ⟨j, b, hb, hj⟩ := H.unpaired (l := l) i hi.2.1 hi.2.2.1 hi.2.2.2
  obtain rfl : j = t := by_contra fun h ↦ hj (he j h)
  have ht : l.val + 1 = 2 * k := by
    by_contra hn
    obtain ⟨a, c, hc, ha⟩ := H.unpaired (l := l) (i - 1)
      (by omega) (by omega) (by unfold i; omega)
    obtain rfl : a = j := by_contra fun h ↦ ha (he a h)
    have hbc : c ≠ b := by intro he'; subst c; omega
    have hcb : c = !b := (by decide : ∀ b c : Bool, c ≠ b → c = !b) b c hbc
    rw [hcb] at hc
    have := H.gap a b
    omega
  exact ⟨by omega, by omega, b, by unfold i at hb; omega⟩

private theorem shorter (x y : Fin (2 * m)) :
    (y - x).val ≤ m ∨ (x - y).val ≤ m := by
  rw [← neg_sub y x, Fin.val_neg]
  split <;> omega

theorem injective (H : Short T e V) : Function.Injective T := by
  have step (x y : Fin (2 * m)) (he : T x = T y) (h : (y - x).val ≤ m) : x = y := by
    by_contra hne
    exact (H.rotate x).different (y - x) (sub_ne_zero.mpr (Ne.symm hne)) h (by simpa)
  intro x y he
  exact (shorter x y).elim (step x y he) fun h ↦ (step y x he.symm h).symm

/-- Choose the shorter orientation of a nonlocal pair. -/
theorem shortcut {t : Fin m} (hn : ¬Local T t) :
    ∃ x l : Fin (2 * m), 2 ≤ l.val ∧ l.val ≤ m ∧
      ∀ j, j ≠ t → T x j = T (x + l) j := by
  unfold Local at hn
  push Not at hn
  obtain ⟨x, y, hne, he, hxy, hyx⟩ := hn
  have step (a b : Fin (2 * m)) (ha : T a t ≠ T b t) (hb : next a ≠ b) :
      2 ≤ (b - a).val := by
    have h₀ := sub_ne_zero.mpr (show b ≠ a from fun h ↦ ha (by rw [h]))
    have h₁ : b - a ≠ 1 := by
      rw [next_eq] at hb
      exact fun h ↦ hb (by rw [← h]; simp)
    have hm := NeZero.pos m
    have hv : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Ne, Fin.ext_iff, hv] at h₁
    have hv' : 0 < (b - a).val := Fin.pos_iff_ne_zero.mpr h₀
    omega
  rcases shorter x y with h | h
  · exact ⟨x, y - x, step x y hne hxy, h, by simpa using he⟩
  · exact ⟨y, x - y, step y x hne.symm hyx, h, by
      simpa using (show ∀ j, j ≠ t → T y j = T x j from fun j hj ↦ (he j hj).symm)⟩

private theorem shifted_middle (H : Short T e V) (x l : Fin (2 * m)) (hl : 2 ≤ l.val)
    (hu : l.val ≤ m) (t : Fin m) (he : ∀ j, j ≠ t → T x j = T (x + l) j) :
    l.val = m ∧ ∃ b i, i.val + 1 = k ∧ e (t, b) = x + (i : Fin (2 * m)) := by
  obtain ⟨hm, _, b, hb⟩ := (H.rotate x).middle l hl hu t (by simpa)
  refine ⟨hm, b, _, hb, ?_⟩
  exact ((Equiv.addLeft x).apply_symm_apply (e (t, b))).symm

/-- Only a direction with diametrically opposite switches can be nonlocal. -/
theorem opposite (H : Short T e V) {t : Fin m} (hn : ¬Local T t) (b : Bool) :
    (e (t, b)).val + m = (e (t, !b)).val ∨ (e (t, !b)).val + m = (e (t, b)).val := by
  obtain ⟨x, l, hl, hu, he⟩ := shortcut hn
  obtain ⟨hm, a, i, hi, ha⟩ := H.shifted_middle x l hl hu t he
  have hz : l + l = 0 := by
    rw [Fin.ext_iff, Fin.val_add_eq_ite, Fin.val_zero]
    split <;> omega
  obtain ⟨_, c, j, hj, hc⟩ := H.shifted_middle (x + l) l hl hu t
    (fun z hz' ↦ by rw [add_assoc, hz, add_zero, he z hz'])
  have hij : i = j := Fin.ext (by omega)
  rw [← hij, add_right_comm, ← ha] at hc
  have hd := congrArg Fin.val hc
  rw [Fin.val_add_eq_ite] at hd
  have hne : a ≠ c := by
    intro he'
    subst c
    split at hd <;> omega
  have he' : (b = a ∧ (!b) = c) ∨ (b = c ∧ (!b) = a) := by
    exact (by decide : ∀ a b c : Bool, a ≠ c →
      (b = a ∧ (!b) = c) ∨ (b = c ∧ (!b) = a)) a b c hne
  rcases he' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> rw [h'] <;> split at hd <;> omega

end Short

end TDCSG.Tiling.SwitchCode
