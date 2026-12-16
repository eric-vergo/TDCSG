/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeBound

/-! # Equality in the switch bound excludes repetitions and shortcuts -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

/-- Equality at logical dimension at least three. -/
structure Optimal (T : Fin (2 * m) → Word m) (e : Fin m × Bool ≃ Fin (2 * m))
    (V : Fin k → Word m → ℂ) : Prop where
  directed : Directed T e
  supported : Supported T V
  code : IsCode V
  recover : ∀ t, Recoverable V {t}
  large : 3 ≤ k
  width : m = 2 * k

namespace Optimal

theorem detects (H : Optimal T e V) (t) : Detects V {t} := by
  have := H.large
  have : NeZero k := ⟨by omega⟩
  exact (H.recover t).detects

theorem active (H : Optimal T e V) : Active V := by
  classical
  have hk := H.large
  have hm := H.width
  have : NeZero k := ⟨by omega⟩
  cases m with
  | zero => omega
  | succ n =>
    intro t b
    by_contra! he
    let f : Fin n ↪ Fin (n + 1) := ⟨t.succAbove, Fin.succAbove_right_injective⟩
    let v : Word (n + 1) := fun _ ↦ !b
    have hp (i w) (hw : V i w ≠ 0) : pad f v (w ∘ f) = w := by
      funext j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hj
        exact pad_apply _ _ _ _
      · have : j = t := by simpa [f] using hj
        subst j
        rw [pad, Function.extend_apply' _ _ _ hj]
        exact (Bool.eq_not_of_ne (he i w hw)).symm
    obtain ⟨hc, hr⟩ := restrict_code f v hp H.code H.recover
    obtain ⟨U, d, hu, hproj⟩ := project H.directed f (by omega)
    suffices 2 * k ≤ n by omega
    apply dimension_le hu _ hc hr hk
    intro i w hw
    obtain ⟨x, hx⟩ := H.supported _ _ hw
    obtain ⟨y, hy⟩ := hproj x
    exact ⟨y, by rw [hy, hx]; exact funext (pad_apply f v w)⟩

open TDCSG.Tensor.CrossingPower.CutSynthesis

/-- Side rank counts occupied rows. The points outside the chosen set
may include arbitrarily many zero rows. -/
theorem side_rank (H : Optimal T e V) (s : Finset (Fin (2 * m))) (t : Fin m) (b : Bool)
    (he : ∀ x, x ∈ s → T x t = b)
    (hh : ∀ x, amp T V x ≠ 0 → T x t = b → x ∈ s) :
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
        (Finset.mem_image_of_mem T (hh x (fun hz ↦ hw' (congrFun hz j)) h))
      rw [ite_eq_right hx]
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      rw [ite_eq_left (he x hx)]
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
theorem interval (H : Optimal T e V) (t : Fin m) (b : Bool)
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
  obtain ⟨hs, ht⟩ := H.side_rank _ t (!b) (fun x ↦ (he x).mp) (fun x _ ↦ (he x).mpr)
  rw [Fin.card_Ioc] at hs ht
  exact ⟨by omega, fun h' ↦ ht (by omega)⟩

theorem gap (H : Optimal T e V) (t : Fin m) (b : Bool) :
    (e (t, b)).val + k ≤ (e (t, !b)).val ∨ (e (t, !b)).val + k ≤ (e (t, b)).val := by
  have hn : e (t, b) ≠ e (t, !b) := e.injective.ne (by simp)
  rcases hn.lt_or_gt with h | h
  · exact .inl (H.interval t b h).1
  · rw [← Bool.not_not b] at h
    simpa using Or.inr (a := (e (t, b)).val + k ≤ (e (t, !b)).val)
      (H.interval t (!b) (by simpa using h)).1

/-- Read the very same code starting at a different row. -/
theorem rotate (H : Optimal T e V) (x : Fin (2 * m)) :
    Optimal (fun y ↦ T (x + y)) (e.trans (Equiv.addLeft x).symm) V := by
  refine ⟨?_, ?_, H.code, H.recover, H.large, H.width⟩
  · intro i j b
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    change e (j, b) = x + i ↔ _
    rw [H.directed, Short.next_eq, Short.next_eq, add_assoc]
  · intro i w hw
    obtain ⟨y, rfl⟩ := H.supported _ _ hw
    exact ⟨y - x, by simp⟩

/-- The first `l` switches contain exactly one occurrence of `t` iff
the endpoints differ there. -/
theorem crosses (H : Optimal T e V) {l : Fin (2 * m)} (t : Fin m) (b : Bool)
    (hx : e (t, b) < l) :
    T 0 t ≠ T l t ↔ l ≤ e (t, !b) := by
  rw [H.directed.eq_walk (NeZero.pos m) 0, H.directed.eq_walk (NeZero.pos m) l]
  have h₀ : (⟨0, by omega⟩ : Fin (2 * m)) = 0 := rfl
  cases b <;> cases hv : T 0 t <;> simp [walk, h₀, hv, hx]

private theorem unpaired (H : Optimal T e V) {l : Fin (2 * m)} (i : ℕ)
    (hi : i < l.val) (hleft : i < k) (hright : l.val ≤ i + k) :
    ∃ (t : Fin m) (b : Bool), (e (t, b)).val = i ∧ T 0 t ≠ T l t := by
  let x : Fin (2 * m) := ⟨i, by omega⟩
  obtain ⟨⟨t, b⟩, h⟩ := e.surjective x
  have hx : (e (t, b)).val = i := congrArg Fin.val h
  refine ⟨t, b, hx, (H.crosses t b (by omega : e (t, b) < l)).mpr ?_⟩
  have := H.gap t b
  omega

omit [NeZero m] in
private theorem successor_val {x : Fin (2 * m)} (hx : x.val + 1 < 2 * m) :
    (next x).val = x.val + 1 := by simp [next, hx]

/-- At a local bit with a tight interval, the first row outside the interval
on the right must be unoccupied. -/
theorem zero_after (H : Optimal T e V) (t : Fin m) (b : Bool) (hl : Local T t)
    (ht : (e (t, b)).val + k = (e (t, !b)).val) : amp T V (next (e (t, !b))) = 0 := by
  have := H.large
  have hi := (H.interval t b (by omega)).2 ht
  let s := Finset.Ioc (e (t, b)) (e (t, !b))
  have hn := successor_val (x := e (t, b)) (by omega)
  let x : s := ⟨next (e (t, b)), Finset.mem_Ioc.mpr (by omega)⟩
  let y : s := ⟨e (t, !b), Finset.mem_Ioc.mpr (by omega)⟩
  have hne : x ≠ y := by
    intro h
    have h' : next (e (t, b)) = e (t, !b) := congrArg Subtype.val h
    omega
  funext i
  have hz := (LinearIndepOn.pair_iff _ hne).mp (hi.linearIndepOn _)
    (conj (amp T V (e (t, b)) i)) (conj (amp T V (next (e (t, !b))) i))
    (funext fun j ↦ hl.cancel H.directed H.supported H.large (H.detects t) b i j)
  simpa using hz.2

private theorem odd_gap (H : Optimal T e V) (l : Fin (2 * m)) (t : Fin m)
    (hn : T 0 t ≠ T l t) (he : ∀ j, j ≠ t → T 0 j = T l j) : l.val ≠ m := by
  let f := fun x : Fin (2 * m) ↦ if x < l then 1 else (0 : ℕ)
  let g := fun j ↦ if e (j, false) < l ∧ e (j, true) < l then 1 else (0 : ℕ)
  have hu : ∑ x, f x = l.val := by
    rw [show ∑ x, f x = ∑ x, if x < l then 1 else 0 from rfl, ← Finset.card_filter,
      show (Finset.univ.filter (· < l)) = Finset.Iio l by ext; simp, Fin.card_Iio]
  have hi (j : Fin m) : (∑ b, f (e (j,b))) = 2 * g j + (if j = t then 1 else 0) := by
    have hh : T 0 j ≠ T l j ↔ j = t := ⟨fun h ↦ by_contra fun hne ↦ h (he j hne), by
      rintro rfl; exact hn⟩
    rw [H.directed.eq_walk (NeZero.pos m) 0, H.directed.eq_walk (NeZero.pos m) l] at hh
    have h₀ : (⟨0, by omega⟩ : Fin (2 * m)) = 0 := rfl
    rw [Fintype.sum_bool]
    cases hv : T 0 j <;> simp [walk, h₀, hv, f, g] at hh ⊢ <;> split_ifs <;> grind
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type] at hu
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum] at hu
  simp at hu
  have := H.width
  omega

private def Tight (e : Fin m × Bool ≃ Fin (2 * m)) (k i : ℕ) :=
  ∃ j b, (e (j, b)).val = i ∧ (e (j, !b)).val = i + k

/-- A run of paired switches is forced, starting at the left endpoint.
Work backwards from the last switch whose mate must be inside. -/
private theorem run (H : Optimal T e V) (l : Fin (2 * m)) (hl : m ≤ l.val + 1)
    (hu : l.val ≤ m) (he : ∀ j b, (e (j, b)).val < l.val - k → T 0 j = T l j)
    (i : ℕ) (hi : i < l.val - k) : Tight e k i := by
  obtain ⟨⟨j, b⟩, h⟩ := e.surjective ⟨i, by omega⟩
  have hx : (e (j, b)).val = i := congrArg Fin.val h
  have hn := he j b (by omega)
  have hb := H.gap j b
  have hk := H.width
  have hlt : (e (j, !b)).val < l.val :=
    lt_of_not_ge fun h ↦ (H.crosses j b (by omega : e (j, b) < l)).mpr h hn
  refine ⟨j, b, hx, ?_⟩
  by_contra hne
  obtain ⟨p, c, hc, hd⟩ := H.run l hl hu he ((e (j, !b)).val - k) (by omega)
  have hsame : e (p, !c) = e (j, !b) := Fin.ext (by omega)
  have hpc := Prod.mk.inj (e.injective hsame)
  have hcb : c = b := by simpa using congrArg Bool.not hpc.2
  rw [hpc.1, hcb] at hc
  omega
termination_by l.val - i

private theorem middle (H : Optimal T e V) (l : Fin (2 * m)) (hl : 2 ≤ l.val)
    (hu : l.val ≤ m) (t : Fin m) (hn : T 0 t ≠ T l t)
    (he : ∀ j, j ≠ t → T 0 j = T l j) :
    (∃ b, (e (t, b)).val + 1 = k) ∧ ∀ i, i + 1 < k → Tight e k i := by
  have := H.large
  have := H.width
  have := H.odd_gap l t hn he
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
  have hb' : (e (j,b)).val + 1 = k := by unfold i at hb; omega
  refine ⟨⟨b, hb'⟩, fun n hn ↦ H.run l (by omega) hu ?_ n (by omega)⟩
  intro p c hc
  apply he
  rintro rfl
  have hbc : c = !b := (by decide : ∀ b c : Bool, c ≠ b → c = !b) b c (by
    intro h; subst c; omega)
  rw [hbc] at hc
  have := H.gap p b
  omega

private theorem shorter (x y : Fin (2 * m)) :
    (y - x).val ≤ m ∨ (x - y).val ≤ m := by
  rw [← neg_sub y x, Fin.val_neg]
  split <;> omega

private theorem shortcut {t : Fin m} (hn : ¬Local T t) :
    ∃ x l : Fin (2 * m), 2 ≤ l.val ∧ l.val ≤ m ∧ T x t ≠ T (x + l) t ∧
      ∀ j, j ≠ t → T x j = T (x + l) j := by
  unfold Local at hn
  push Not at hn
  obtain ⟨x, y, hne, he, hxy, hyx⟩ := hn
  have step (a b : Fin (2 * m)) (ha : T a t ≠ T b t) (hb : next a ≠ b) :
      2 ≤ (b - a).val := by
    have h₀ := sub_ne_zero.mpr (show b ≠ a from fun h ↦ ha (by rw [h]))
    have h₁ : b - a ≠ 1 := by
      rw [Short.next_eq] at hb
      exact fun h ↦ hb (by rw [← h]; simp)
    have hm := NeZero.pos m
    have hv : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Ne, Fin.ext_iff, hv] at h₁
    have hv' : 0 < (b - a).val := Fin.pos_iff_ne_zero.mpr h₀
    omega
  rcases shorter x y with h | h
  · exact ⟨x, y - x, step x y hne hxy, h, by simpa using hne, by simpa using he⟩
  · exact ⟨y, x - y, step y x hne.symm hyx, h, by simpa using hne.symm, by
      simpa using (show ∀ j, j ≠ t → T y j = T x j from fun j hj ↦ (he j hj).symm)⟩

/-- A pair of successive tight intervals would force a new run starting
at the very next switch. -/
private theorem shift (H : Optimal T e V) {i : ℕ} (ha : Tight e k i)
    (hb : Tight e k (i + 1)) (hi : i < k) :
    ∀ n, n + 1 < k → Tight e k (i + 1 + n) := by
  obtain ⟨t, b, ht, ht'⟩ := ha
  obtain ⟨s, c, hs, hs'⟩ := hb
  have hk := H.large
  have hm := H.width
  have hn : ¬Local T t := by
    intro hl
    have hz := H.zero_after t b hl (by omega)
    have he : next (e (t, !b)) = e (s, !c) := Fin.ext (by
      rw [successor_val (by omega)]
      omega)
    rw [he] at hz
    have hw := (H.interval s c (by omega)).2 (by omega)
    exact hw.ne_zero ⟨e (s, !c), Finset.mem_Ioc.mpr (by omega)⟩ hz
  obtain ⟨x, l, hl, hu, hd, he⟩ := shortcut hn
  obtain ⟨⟨a, ha⟩, hr⟩ := (H.rotate x).middle l hl hu t (by simpa) (by simpa)
  let f := e.trans (Equiv.addLeft x).symm
  have hval (p) : (e p).val = if (2 * m) ≤ x.val + (f p).val then
      x.val + (f p).val - 2 * m else x.val + (f p).val := by
    have hh : e p = x + f p := ((Equiv.addLeft x).apply_symm_apply _).symm
    exact (congrArg Fin.val hh).trans (Fin.val_add_eq_ite _ _)
  change (f (t, a)).val + 1 = k at ha
  have hab : a = !b := by
    apply Bool.eq_not_of_ne
    rintro rfl
    obtain ⟨p, d, hp, hp'⟩ := hr 0 (by omega)
    change (f (p, d)).val = 0 at hp
    change (f (p, !d)).val = 0 + k at hp'
    have heq : e (p, !d) = e (s, c) := by
      apply Fin.ext
      have := hval (t, a)
      have := hval (p, !d)
      split_ifs at * <;> omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective heq)
    rw [Bool.not_not] at hs'
    have := hval (p, d)
    have := hval (t, a)
    split_ifs at * <;> omega
  rw [hab] at ha
  have hx : x.val = i + 1 := by
    have := hval (t, !b)
    split at this <;> omega
  intro n hn
  obtain ⟨p, d, hp, hp'⟩ := hr n hn
  change (f (p, d)).val = n at hp
  change (f (p, !d)).val = n + k at hp'
  refine ⟨p, d, ?_, ?_⟩ <;> rw [hval] <;> split <;> omega

private theorem no_run (H : Optimal T e V) (ha : Tight e k 0) (hb : Tight e k 1) : False := by
  have := H.large
  have hr := H.shift ha hb (by omega)
  have hr' := H.shift (i := 1) hb (hr 1 (by omega)) (by omega)
  obtain ⟨j, b, hj, hj'⟩ := ha
  obtain ⟨p, c, hp, hp'⟩ := hr' (k - 2) (by omega)
  have heq : e (j, !b) = e (p, c) := Fin.ext (by omega)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective heq)
  rw [Bool.not_not] at hp'
  omega

theorem local_bits (H : Optimal T e V) (t : Fin m) : Local T t := by
  by_contra hn
  have := H.large
  obtain ⟨x, l, hl, hu, hd, he⟩ := shortcut hn
  obtain ⟨-, hr⟩ := (H.rotate x).middle l hl hu t (by simpa) (by simpa)
  exact (H.rotate x).no_run (hr 0 (by omega)) (hr 1 (by omega))

theorem injective (H : Optimal T e V) : Function.Injective T := by
  have step (x y : Fin (2 * m)) (he : T x = T y) (h : (y - x).val ≤ m) : x = y := by
    by_contra hne
    have hk := H.large
    have hm := H.width
    have hn : 0 < (y - x).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hu : m ≤ (y - x).val := by
      by_contra! hlt
      obtain ⟨t, _, _, ht⟩ := (H.rotate x).unpaired (l := y - x)
        (min (k - 1) ((y - x).val - 1)) (by omega) (by omega) (by omega)
      exact ht (by simp [he])
    have hr := (H.rotate x).run (y - x) (by omega) h (fun _ _ _ ↦ by simp [he])
    exact (H.rotate x).no_run (hr 0 (by omega)) (hr 1 (by omega))
  intro x y he
  exact (shorter x y).elim (step x y he) fun h ↦ (step y x he.symm h).symm

end Optimal
end TDCSG.Tiling.SwitchCode
