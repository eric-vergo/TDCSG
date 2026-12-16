/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeSpacing

/-! # The singleton erasure bound for arbitrary directed switch walks -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

namespace Short

variable [NeZero m]

omit [NeZero m] in
private theorem successor_val {x : Fin (2 * m)} (hx : x.val + 1 < 2 * m) :
    (next x).val = x.val + 1 := by simp [next, hx]

/-- At a local bit with a tight interval, the first row outside the interval
on the right must be unoccupied. -/
theorem zero_after (H : Short T e V) (t : Fin m) (b : Bool) (hl : Local T t)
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

private theorem interior_mate (H : Short T e V) {l : Fin (2 * m)} (hm : l.val + 1 = 2 * k)
    (t : Fin m) (a : Bool) (ha : (e (t, a)).val + 1 = k)
    (he : ∀ j, j ≠ t → T 0 j = T l j) (i : ℕ) (hi : i + 1 < k) :
    ∃ j b, (e (j, b)).val = i ∧ i + k ≤ (e (j, !b)).val ∧ (e (j, !b)).val < l.val := by
  let x : Fin (2 * m) := ⟨i, by omega⟩
  obtain ⟨⟨j, b⟩, hx⟩ := e.surjective x
  have hb : (e (j, b)).val = i := congrArg Fin.val hx
  have hn : j ≠ t := by
    intro h
    subst j
    rcases (by decide : ∀ a b : Bool, b = a ∨ b = !a) a b with h' | h'
    · rw [h'] at hb
      omega
    · rw [h'] at hb
      have := H.gap t a
      omega
  have := H.gap j b
  refine ⟨j, b, hb, by omega, ?_⟩
  exact lt_of_not_ge fun h ↦ (H.crosses j b (by omega : e (j, b) < l)).mpr h (he j hn)

/-- The two positions immediately before the middle give consecutive
tight intervals. The second supplies a nonzero row forbidden by the first. -/
private theorem no_shortcut (H : Short T e V) (l : Fin (2 * m)) (hl : 2 ≤ l.val)
    (hu : l.val ≤ m) (t : Fin m) (he : ∀ j, j ≠ t → T 0 j = T l j) : False := by
  have hk := H.large
  obtain ⟨hm, hk', a, ha⟩ := H.middle l hl hu t he
  obtain ⟨j, b, hb, hb', hb''⟩ := H.interior_mate (by omega) t a ha he (k - 3) (by omega)
  obtain ⟨p, c, hc, hc', hc''⟩ := H.interior_mate (by omega) t a ha he (k - 2) (by omega)
  have hn : e (j, !b) ≠ e (p, !c) := by
    intro h
    have hp := Prod.mk.inj (e.injective h)
    have hbc : b = c := by simpa using congrArg Bool.not hp.2
    rw [hp.1, hbc] at hb
    omega
  have hj : Local T j := by
    by_contra h
    have := H.opposite h b
    omega
  have hz := H.zero_after j b hj (by omega)
  have hi := (H.interval p c (by omega)).2 (by omega)
  have hnext : next (e (j, !b)) = e (p, !c) := by
    apply Fin.ext
    rw [successor_val (by omega)]
    omega
  rw [hnext] at hz
  exact hi.ne_zero ⟨e (p, !c), Finset.mem_Ioc.mpr (by omega)⟩ hz

theorem local_of_short (H : Short T e V) (t : Fin m) : Local T t := by
  by_contra hn
  obtain ⟨x, l, hl, hu, he⟩ := shortcut hn
  exact (H.rotate x).no_shortcut l hl hu t (by simpa using he)

end Short

/-- In dimension at least three, any encoder supported on a directed
double occurrence walk and correcting every known singleton erasure
requires at least twice its logical dimension in physical bits. The walk
may repeat rows and the actual support may fix any number of bits. -/
theorem dimension_le (h : Directed T e) (hs : Supported T V) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) (hk : 3 ≤ k) : 2 * k ≤ m := by
  obtain ⟨n, U, d, W, hn, hu, hw, ha, hc', hr'⟩ := reduce_active h hs hc hr (by omega)
  apply le_trans _ hn
  by_contra! hlt
  have : NeZero k := ⟨by omega⟩
  have : NeZero n := by
    have h₀ := hc' 0 0
    by_contra hn'
    have hz : n = 0 := not_ne_iff.mp fun hne ↦ hn' ⟨hne⟩
    have hall (w) : W 0 w = 0 := by
      by_contra he
      obtain ⟨x, _⟩ := hw _ _ he
      have := x.isLt
      omega
    simp [overlap, hall] at h₀
  have H : Short U d W := ⟨hu, hw, ha, fun t ↦ (hr' t).detects, hk, hlt⟩
  exact hlt.not_ge (card_le hu H.injective H.local_of_short hw ha hc' hr' hk)

open TDCSG.Tensor.CrossingPower.CutSynthesis

/-- Relabel the two visits by their departing bit. The starting mask and
the order of the visits in the supplied enumeration are arbitrary. -/
theorem walk_directed (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∃ d, Directed (fun x ↦ walk e v x.val) d := by
  let T := fun x : Fin (2 * m) ↦ walk e v x.val
  let key := fun p : Fin m × Bool ↦ (p.1, T (e p) p.1)
  have hdiff (j : Fin m) : T (e (j, false)) j ≠ T (e (j, true)) j := by
    have hn : e (j, false) ≠ e (j, true) := e.injective.ne (by simp)
    rcases hn.lt_or_gt with h | h <;> cases hv : v j <;>
      simp [T, walk, hv, h, not_lt_of_ge h.le]
  have hinj : Function.Injective key := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h : i = j := congrArg Prod.fst he
    subst j
    have he' : T (e (i, a)) i = T (e (i, b)) i := congrArg Prod.snd he
    cases a <;> cases b
    · rfl
    · exact (hdiff i he').elim
    · exact (hdiff i he'.symm).elim
    · rfl
  let u := Equiv.ofBijective key ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨u.symm.trans e, fun i j b ↦ ?_⟩
  rw [Equiv.trans_apply, walk_change_iff]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := u.surjective (j, b)
    rw [← hp, Equiv.symm_apply_apply] at h
    obtain ⟨l, a⟩ := p
    have hkey : (l, T (e (l, a)) l) = (j, b) := hp
    cases hkey
    exact ⟨by rw [← h], a, h⟩
  · rintro ⟨hb, a, rfl⟩
    have he : u (j, a) = (j, b) := Prod.ext rfl hb
    rw [← he, Equiv.symm_apply_apply]

/-- The dimension bound for a switch walk as supplied to affine cuts and
ordered sensors, without any orientation convention on the input. -/
theorem walk_dimension_le (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    (hs : Supported (fun x ↦ walk e v x.val) V) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) (hk : 3 ≤ k) : 2 * k ≤ m := by
  obtain ⟨_, hd⟩ := walk_directed e v
  exact dimension_le hd hs hc hr hk

end TDCSG.Tiling.SwitchCode
