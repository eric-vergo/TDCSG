/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankQutritTurns

/-! # Alternating support at equality -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

namespace Optimal

variable [NeZero m]

open Ray TDCSG.Tensor.CrossingPower.CutSynthesis

private theorem side_iff (H : Optimal T e V) {t : Fin m} {b : Bool}
    (h : e (t, b) < e (t, !b)) (x : Fin (2 * m)) :
    T x t = !b ↔ e (t, b) < x ∧ x ≤ e (t, !b) := by
  have hi := before H.directed t b
  rw [H.directed.eq_walk (NeZero.pos m)] at hi ⊢
  cases b <;> simp [walk] at h hi ⊢ <;> grind

/-- If consecutive switches have consecutive mates in the same order,
the intervening rows have the same outer product. -/
private theorem equal_forms (H : Optimal T e V) {t s : Fin m} {b c : Bool}
    (hl : (e (t, b)).val + 1 = (e (s, c)).val)
    (hr : (e (t, !b)).val + 1 = (e (s, !c)).val)
    (h : e (s, c) < e (t, !b)) (i j : Fin k) :
    conj (amp T V (e (s, c)) i) * amp T V (e (s, c)) j =
      conj (amp T V (e (s, !c)) i) * amp T V (e (s, !c)) j := by
  obtain ⟨p, -, hp⟩ := H.supported.side H.injective H.active (H.detects t) (!b)
  obtain ⟨q, -, hq⟩ := H.supported.side H.injective H.active (H.detects s) (!c)
  let A : Matrix (Fin k) Bool ℂ :=
    Matrix.of fun a d ↦ if d then conj (amp T V (e (s, c)) a) else -conj (amp T V (e (s, !c)) a)
  let B : Matrix Bool (Fin k) ℂ :=
    Matrix.of fun d a ↦ if d then amp T V (e (s, c)) a else amp T V (e (s, !c)) a
  have hform (a d) : (A * B) a d =
      conj (amp T V (e (s, c)) a) * amp T V (e (s, c)) d -
      conj (amp T V (e (s, !c)) a) * amp T V (e (s, !c)) d := by
    simp [Matrix.mul_apply, A, B, sub_eq_add_neg]
  have hc : Scalar fun a d ↦ (A * B) a d := by
    refine ⟨p - q, fun a d ↦ ?_⟩
    have hh : (if a = d then p - q else 0) =
        (if a = d then p else 0) - (if a = d then q else 0) := by split <;> simp
    dsimp only
    rw [hform, hh, ← hp, ← hq, ← Finset.sum_sub_distrib]
    let w := fun x ↦ conj (amp T V x a) * amp T V x d
    suffices ∑ x, ((if T x t = !b then w x else 0) - (if T x s = !c then w x else 0)) =
        ∑ x, ((if e (s, c) = x then w x else 0) - (if e (s, !c) = x then w x else 0)) by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
      rw [Finset.sum_sub_distrib]
      exact this.symm
    apply Finset.sum_congr rfl
    intro x _
    simp only [H.side_iff (t := t) (b := b) (by omega), H.side_iff (t := s) (b := c) (by omega)]
    split_ifs <;> first | rfl | omega | simp
  have := H.large
  have hz := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M i j)
    (scalar_zero (by simp; omega) A B hc)
  change (A * B) i j = 0 at hz
  exact sub_eq_zero.mp ((hform _ _).symm.trans hz)

omit [NeZero m] in
private theorem same_ray {x y : Fin (2 * m)} {r : Ray T V}
    (hx : x ∈ fiber r)
    (he : ∀ i j, conj (amp T V x i) * amp T V x j = conj (amp T V y i) * amp T V y j) :
    y ∈ fiber r := by
  obtain ⟨hn, hr⟩ := (mem _ _).mp hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  change amp T V x i ≠ 0 at hi
  have hj : amp T V y i ≠ 0 := by
    intro hz
    simpa [hz, hi] using he i i
  refine (mem _ _).mpr ⟨fun h ↦ hj (congrFun h i), ?_⟩
  have h : conj (amp T V x i) • amp T V x = conj (amp T V y i) • amp T V y :=
    funext (he i)
  symm
  rw [← hr, ← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (show
    conj (amp T V x i) ≠ 0 by simp [hi])), h,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by simp [hj]))]

private theorem no_chain (H : Optimal T e V) (h0 : Edge T V 0)
    (h1 : Edge T V (next 0)) : False := by
  have hk := H.large
  have hm := H.width
  obtain ⟨⟨t, b⟩, ht⟩ := e.surjective 0
  obtain ⟨⟨s, c⟩, hs⟩ := e.surjective (next 0)
  rw [← ht] at h0
  rw [← hs] at h1
  have htv : (e (t, b)).val = 0 := by rw [ht, Fin.val_zero]
  have hsv : (e (s, c)).val = 1 := by rw [hs]; simp [next, show 0 + 1 < 2 * m by omega]
  have htv' := H.diameter t b h0
  rw [ht, sub_zero] at htv'
  have hsv' : (e (s, !c)).val = m + 1 := by
    have hh := H.diameter s c h1
    have hv := congrArg Fin.val (sub_add_cancel (e (s, !c)) (e (s, c)))
    rw [Fin.val_add_eq_ite] at hv
    split at hv <;> omega
  have hy : turn e (e (t, b)) = e (s, !c) := by
    rw [turn_apply]
    apply Fin.ext
    simp [next, htv', hsv', show m + 1 < 2 * m by omega]
  obtain ⟨r, hr⟩ := has_ray h0.1
  have hcard := (H.edge_three h0 hr).1
  have hr' := turn_mem H.directed H.local_bits H.supported H.detects H.large r hr h0.2
  rw [hy] at hr'
  have hr'' := same_ray (y := e (s, c)) hr' fun i j ↦
    (H.equal_forms (t := t) (s := s) (b := b) (c := c) (by omega) (by omega)
      (by omega) i j).symm
  have hz := turn_mem H.directed H.local_bits H.supported H.detects H.large r hr'' h1.2
  have hval : (turn e (e (s, c))).val = m + 2 := by
    rw [turn_apply]
    simp [next, hsv', show m + 1 + 1 < 2 * m by omega]
  have hh := Finset.card_le_card (Finset.insert_subset hz (Finset.insert_subset hr'
    (Finset.insert_subset hr'' (Finset.singleton_subset_iff.mpr hr))))
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_pair (by omega)] at hh
  omega

/-- Neighboring occupied rows cannot occur. -/
theorem isolated (H : Optimal T e V) (x : Fin (2 * m)) (hx : amp T V x ≠ 0) :
    amp T V (next x) = 0 := by
  by_contra hn
  obtain ⟨y, hy, hz⟩ := H.chain (x := x) ⟨hx, hn⟩
  exact (H.rotate y).no_chain (rotate_edge hy _ _ (add_zero _))
    (rotate_edge hz _ _ (by simp [Short.next_eq]))


omit [NeZero m] in
private theorem side_size (H : Optimal T e V) (j : Fin m) (b : Bool) :
    k ≤ ((live T V).filter fun x ↦ T x j = b).card := by
  exact (H.side_rank _ j b (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    (by intro x hx hb; simp [live, hx, hb])).1

theorem alternating (H : Optimal T e V) (x : Fin (2 * m)) :
    amp T V (next x) ≠ 0 ↔ amp T V x = 0 := by
  classical
  have hcard : 2 * k ≤ (live T V).card := by
    have := H.side_size 0 true
    have := H.side_size 0 false
    have he := Finset.card_filter_add_card_filter_not (s := live T V)
      (fun z ↦ T z 0 = true)
    simp only [Bool.not_eq_true] at he
    omega
  have hs : (live T V).image next ⊆ (live T V)ᶜ := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have := H.isolated _ (Finset.mem_filter.mp hz).2
    simp [live, this]
  have heq := Finset.eq_of_subset_of_card_le hs (by
    rw [Finset.card_image_of_injective _ next_injective, Finset.card_compl,
      Fintype.card_fin]
    have := H.width
    omega)
  have hn : next x ∈ (live T V)ᶜ ↔ x ∈ live T V := by
    rw [← heq]; simp [next_injective.eq_iff]
  simp [live] at hn
  tauto

private theorem even_support (H : Optimal T e V) (h : amp T V 0 ≠ 0) (x : Fin (2 * m)) :
    amp T V x ≠ 0 ↔ x.val % 2 = 0 := by
  obtain ⟨n, hn⟩ := x
  induction n with
  | zero => exact iff_of_true h rfl
  | succ n ih =>
    let y : Fin (2 * m) := ⟨n, by omega⟩
    have hy : next y = ⟨n + 1, hn⟩ := by simp [next, y, hn]
    rw [← hy, H.alternating, hy, ← not_ne_iff, ih]
    simp only
    omega

private theorem antipodal_zero (H : Optimal T e V) (h : amp T V 0 ≠ 0) (j : Fin m) :
    T ⟨m, by have := NeZero.pos m; omega⟩ j = !(T 0 j) := by
  let u : Fin (2 * m) := ⟨m, by have := NeZero.pos m; omega⟩
  apply Bool.eq_not_of_ne
  intro he
  have hm := H.width
  obtain ⟨b, hb⟩ : ∃ b, e (j, b) < e (j, !b) := by
    rcases (e.injective.ne (show (j, false) ≠ (j, true) by simp)).lt_or_gt with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hside := H.side_iff hb
  have hz : T 0 j ≠ !b := by rw [Ne, hside]; simp
  have hu : ¬(e (j, b) < u ∧ u ≤ e (j, !b)) := fun hn ↦ hz (he.symm.trans ((hside u).mpr hn))
  let s := (live T V).filter fun x ↦ T x j = !b
  have hs : k ≤ s.card := H.side_size j (!b)
  have hval (x : s) : x.val.val % 2 = 0 ∧
      (e (j, b)).val < x.val.val ∧ x.val.val ≤ (e (j, !b)).val := by
    obtain ⟨hx, hj⟩ := Finset.mem_filter.mp x.property
    exact ⟨(H.even_support h _).mp (Finset.mem_filter.mp hx).2, (hside _).mp hj⟩
  let a := if e (j, b) < u then 0 else m
  have hlim (x : s) : a < x.val.val ∧ x.val.val < a + m := by
    have := hval x
    have : u.val = m := rfl
    unfold a
    split <;> omega
  have ha : a % 2 = 0 := by unfold a; split <;> omega
  let f := fun x : s ↦ (⟨(x.val.val - a) / 2 - 1, by
    have := hlim x; have := H.large; omega⟩ : Fin (k - 1))
  have hf : Function.Injective f := by
    intro x y hxy
    have := hval x
    have := hval y
    have := hlim x
    have := hlim y
    simp only [f, Fin.mk.injEq] at hxy
    exact Subtype.ext (Fin.ext (by omega))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fin] at this
  omega

/-- Shift the origin to an occupied row. The code uses exactly every
second position and half a cycle exchanges complementary occupied words. -/
theorem paired (H : Optimal T e V) :
    ∃ U d, Optimal U d V ∧ Set.range T = Set.range U ∧
      (∀ x, amp U V x ≠ 0 ↔ x.val % 2 = 0) ∧
      ∀ x : Fin (2 * m), x.val % 2 = 0 → ∀ j,
        U (x + ⟨m, by have := NeZero.pos m; omega⟩) j = !(U x j) := by
  obtain ⟨i, w, hw, -⟩ := H.active 0 true
  obtain ⟨a, rfl⟩ := H.supported i w hw
  have h : amp (fun y ↦ T (a + y)) V 0 ≠ 0 := fun hz ↦
    hw (by simpa [amp] using congrFun hz i)
  have ha := H.rotate a
  refine ⟨_, _, ha, Set.ext fun w ↦ ?_, ha.even_support h, ?_⟩
  · constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b - a, by simp⟩
    · rintro ⟨b, rfl⟩
      exact ⟨a + b, rfl⟩
  · intro x hx j
    have hs : amp (fun z ↦ T (a + (x + z))) V 0 ≠ 0 := by
      simpa [amp, funext_iff] using (ha.even_support h x).mpr hx
    simpa using (ha.rotate x).antipodal_zero hs j

end Optimal
end TDCSG.Tiling.SwitchCode
