/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankQutritSpacing

/-! # Live switches at equality -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

namespace Optimal

variable [NeZero m]

open Ray

/-- At equality every line costs at most four. A line of cost above
two must carry both values of every bit. -/
theorem sharp_cost (H : Optimal T e V) (r : Ray T V) :
    cost r ≤ 4 ∧ (2 < cost r → ∀ t b, ∃ x ∈ fiber r, T x t = b) := by
  classical
  let q (s : Ray T V) := if ∃ t b, ∀ x ∈ fiber s, T x t ≠ b then 2 else 4
  have hq (s : Ray T V) : q s ≤ cost s := by
    by_cases hs : cost s < 4
    · have hc := constant_of_cost_lt H.directed H.injective H.local_bits H.supported H.active
        H.code H.detects H.large s hs
      have := cost_lower H.directed H.injective H.local_bits H.supported H.active
        H.code H.detects H.large s
      have := Finset.card_pos.mpr (nonempty s)
      rw [show q s = 2 from ite_eq_left hc]
      omega
    unfold q
    split <;> omega
  have hlo := budget H.supported H.injective H.active H.code H.detects q
    (by intro; unfold q; split <;> omega)
    (by intro s; unfold q; split <;> simp_all only [implies_true]; omega)
  have hh : cost r ≤ q r := by
    by_contra! he
    have := (hlo.trans_lt (Finset.sum_lt_sum (fun s _ ↦ hq s)
      ⟨r, Finset.mem_univ _, he⟩)).trans_le total_cost
    have := H.width
    omega
  unfold q at hh
  split at hh
  · exact ⟨by omega, fun h ↦ False.elim (by omega)⟩
  rename_i hn
  push Not at hn
  exact ⟨hh, fun _ ↦ hn⟩

/-- An occupied edge and its opposite edge have opposite amplitude lines. -/
def Edge (T : Fin (2 * m) → Word m) (V : Fin k → Word m → ℂ) (x : Fin (2 * m)) :=
  amp T V x ≠ 0 ∧ amp T V (next x) ≠ 0

omit [NeZero m] in
theorem has_ray {x : Fin (2 * m)} (hx : amp T V x ≠ 0) :
    ∃ r : Ray T V, x ∈ fiber r := by
  have hh : x ∈ live T V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact ⟨⟨_, Finset.mem_image_of_mem _ hh⟩, (mem _ _).mpr ⟨hx, rfl⟩⟩

theorem opposite (H : Optimal T e V) (t : Fin m) (b : Bool)
    (hx : Edge T V (e (t, b))) : Edge T V (e (t, !b)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx.2
  have h := (H.local_bits t).cancel H.directed H.supported H.large (H.detects t) b i j
  have hn : conj (amp T V (e (t, b)) i) * amp T V (next (e (t, b))) j ≠ 0 :=
    mul_ne_zero (by simpa using hi) hj
  constructor <;> intro hz <;> simp [hz, hn] at h

theorem edge_three (H : Optimal T e V) {x : Fin (2 * m)}
    (hx : Edge T V x) {r : Ray T V} (hr : x ∈ fiber r) :
    (fiber r).card = 3 ∧ ∃ y ∈ fiber r, y ≠ x ∧ turn e x ≠ x ∧ y ≠ turn e x ∧
      fiber r = {x, turn e x, y} ∧ (∀ j b, ∃ w ∈ fiber r, T w j = b) := by
  have ht := turn_mem H.directed H.local_bits H.supported H.detects H.large r hr hx.2
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  have hg := H.gap t b
  have hk := H.large
  have ht' : turn e (e (t, b)) ≠ e (t, b) := by
    intro he
    have hsub := Finset.singleton_subset_iff.mpr hr
    exact nonscalar r hsub (Finset.singleton_nonempty _) (by omega)
      (closed_scalar H.directed H.supported H.injective H.active H.code H.detects _
        (Finset.singleton_nonempty _) (by simpa using he))
  have hlow := cost_lower H.directed H.injective H.local_bits H.supported H.active
    H.code H.detects H.large r
  have hb := Finset.card_le_card (Finset.insert_subset ht (Finset.singleton_subset_iff.mpr hr))
  rw [Finset.card_pair ht'] at hb
  obtain ⟨hu, hall⟩ := H.sharp_cost r
  specialize hall (by omega)
  obtain ⟨y, hy, hy'⟩ := hall t (!b)
  have hn : y ≠ e (t, b) := by rintro rfl; simp [before H.directed] at hy'
  have hn' : y ≠ turn e (e (t, b)) := by
    rintro rfl; simp [turn_apply, after H.directed] at hy'
  have heq : fiber r = {e (t, b), turn e (e (t, b)), y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hr (Finset.insert_subset ht
      (Finset.singleton_subset_iff.mpr hy)))
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm ht', Ne.symm hn]),
      Finset.card_pair (Ne.symm hn')]
    omega
  refine ⟨?_, y, hy, hn, ht', hn', heq, hall⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [Ne.symm ht', Ne.symm hn]),
    Finset.card_pair (Ne.symm hn')]

/-- Two out of the three positions have an occupied successor. The turn
of at least one of them must itself have an occupied successor. -/
theorem chain (H : Optimal T e V) {x : Fin (2 * m)} (hx : Edge T V x) :
    ∃ y, Edge T V y ∧ Edge T V (next y) := by
  classical
  obtain ⟨r, hr⟩ := has_ray hx.1
  have hc := (H.edge_three hx hr).1
  have hu := (H.sharp_cost r).1
  unfold cost at hu
  let s := (fiber r).filter fun x ↦ amp T V (next x) ≠ 0
  let u := (fiber r).filter fun x ↦ amp T V (next x) = 0
  have hsu : u.card + s.card = (fiber r).card :=
    Finset.card_filter_add_card_filter_not (fun x ↦ amp T V (next x) = 0)
  by_contra! hn
  have hsub : s.image (turn e) ⊆ u := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hz', hn'⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨turn_mem H.directed H.local_bits H.supported H.detects
      H.large r hz' hn', ?_⟩
    obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective z
    have ho := H.opposite t b ⟨((mem r _).mp hz').1, hn'⟩
    rw [turn_apply]
    by_contra he
    exact hn _ ho ⟨ho.2, he⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (turn_injective e)] at this
  change (fiber r).card + u.card ≤ 4 at hu
  omega

open TDCSG.Tensor.CrossingPower.CutSynthesis

/-- The arc from a live switch to its mate contains at least one
switch of every coordinate, counting its left endpoint only. -/
private theorem wide (H : Optimal T e V) (t : Fin m) (b : Bool)
    (h0 : e (t, b) = 0) (hx : Edge T V (e (t, b))) : m ≤ (e (t, !b)).val := by
  obtain ⟨r, hr⟩ := has_ray hx.1
  obtain ⟨-, y, -, -, -, -, heq, hall⟩ := H.edge_three hx hr
  let l := e (t, !b)
  have hg := H.gap t b
  have hk := H.large
  have hl : (0 : Fin (2 * m)) < l := by
    rw [h0, Fin.val_zero] at hg
    exact Fin.pos_iff_ne_zero.mpr (by unfold l; intro h; rw [h, Fin.val_zero] at hg; omega)
  have hy : y ≤ l := by
    obtain ⟨w, hw, hwt⟩ := hall t (!b)
    rw [heq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, turn_apply] at hw
    rcases hw with rfl | rfl | rfl
    · simp [before H.directed] at hwt
    · simp [after H.directed] at hwt
    · have hh := before H.directed t b
      rw [h0] at hh
      rw [H.directed.eq_walk (NeZero.pos m)] at hh hwt
      unfold l
      cases b <;> simp [walk, h0] at hwt hh ⊢ <;> grind
  have exists_switch (j : Fin m) : ∃ c, e (j, c) < l := by
    by_cases hj : j = t
    · subst j; exact ⟨b, h0.symm ▸ hl⟩
    obtain ⟨w, hw, hw'⟩ := hall j (!(T 0 j))
    have hd : T w j ≠ T 0 j := by simp [hw']
    rw [heq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, turn_apply] at hw
    by_contra! h
    have iden (z : Fin (2 * m)) (hz : z ≤ l) : T z j = T 0 j := by
      rw [H.directed.eq_walk (NeZero.pos m) z]
      have h₀ : (⟨0, by omega⟩ : Fin (2 * m)) = 0 := rfl
      simp [walk, h₀, not_lt_of_ge (hz.trans (h true)), not_lt_of_ge (hz.trans (h false))]
    apply hd
    rcases hw with rfl | rfl | rfl
    · rw [h0]
    · exact (unchanged H.directed t (!b) j hj).symm.trans (iden l le_rfl)
    · exact iden _ hy
  choose c hc using exists_switch
  let f (j : Fin m) : Fin l.val := ⟨(e (j, c j)).val, hc j⟩
  have hi : Function.Injective f := by
    intro i j hh
    have he : e (i, c i) = e (j, c j) := Fin.ext (congrArg (Fin.val (n := l.val)) hh)
    exact congrArg Prod.fst (e.injective he)
  simpa [l] using Fintype.card_le_of_injective _ hi

theorem rotate_edge {x : Fin (2 * m)} (hx : Edge T V x)
    (a z : Fin (2 * m)) (hz : a + z = x) : Edge (fun y ↦ T (a + y)) V z := by
  subst x
  simp only [Edge, Short.next_eq, add_assoc] at hx ⊢
  exact hx

private theorem arc (H : Optimal T e V) (t : Fin m) (b : Bool)
    (hx : Edge T V (e (t, b))) : m ≤ (e (t, !b) - e (t, b)).val := by
  let a := e (t, b)
  let d := e.trans (Equiv.addLeft a).symm
  have he (p) : d p = e p - a := by
    apply (Equiv.addLeft a).injective
    rw [show d p = (Equiv.addLeft a).symm (e p) from rfl, Equiv.apply_symm_apply]
    simp
  rw [← show d (t, !b) = _ from he _]
  apply (H.rotate a).wide t b (by change d _ = _; rw [he, sub_self])
  exact rotate_edge hx _ _ ((Equiv.addLeft a).apply_symm_apply _)

theorem diameter (H : Optimal T e V) (t : Fin m) (b : Bool)
    (hx : Edge T V (e (t, b))) : (e (t, !b) - e (t, b)).val = m := by
  have := H.arc t b hx
  have hu := H.arc t (!b) (H.opposite t b hx)
  rw [Bool.not_not, ← neg_sub, Fin.val_neg] at hu
  split at hu <;> omega

end Optimal
end TDCSG.Tiling.SwitchCode
