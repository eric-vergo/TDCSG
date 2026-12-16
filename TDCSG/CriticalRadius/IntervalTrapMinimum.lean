/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.IntervalTrap
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Algebraic minimum over interval placements

For fixed words and displacements, let the base, length and every cut
vary. Closed cells may coalesce. The length cannot tend to zero because
each nonzero step needs room inside the carrier.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalTrap

open Set Metric Filter Family Supercritical Physics.SpinMask Walls.MixedSpelling
open scoped Topology

variable {ι : Type*} {m n : ℕ} {r L x : ℝ} {c v : ℂ} {a b d : ι → ℝ} {w : ι → Word}

private theorem Certificate.norm_le (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (he : Escapes d) (hx : x ∈ Icc 0 L) : ‖c + x • v‖ ≤ r + 1 := by
  obtain ⟨i, hi⟩ := H.cover x hx
  have hw : w i ≠ [] := by
    intro hw
    have hd : d i ≠ 0 := by simpa using he [i] (by simp)
    have eq := H.shift i 0
    rw [hw, point, zero_add] at eq
    exact smul_ne_zero hd H.ne eq.symm
  have aux {u : Word} {p : ℂ} (hu : u ≠ []) (hv : Active m n r u p) : ‖p‖ ≤ r + 1 := by
    induction u with
    | nil => exact (hu rfl).elim
    | cons block u ih =>
      obtain ⟨b, k⟩ := block
      by_cases h : u = []
      · subst u
        exact (norm_le_dist_center p b).trans (add_le_add hv.2 le_rfl)
      · exact ih h hv.1
  exact aux hw (H.active hN i hi)

private abbrev Params (ι : Type*) := ℝ × ℂ × ℝ × (ι → ℝ) × (ι → ℝ)

private def feasible (m n : ℕ) (v : ℂ) (d : ι → ℝ) (w : ι → Word) : Set (Params ι) :=
  {p | Certificate m n p.1 p.2.1 v p.2.2.1 p.2.2.2.1 p.2.2.2.2 d w}

variable [Finite ι]

private theorem Certificate.closed (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (he : Escapes d) : IsClosed (feasible m n v d w) := by
  let S := feasible m n v d w
  apply isClosed_of_closure_subset
  intro p hp
  have pass {f g : Params ι → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ y ∈ S, f y ≤ g y) : f p ≤ g p :=
    closure_minimal (t := {y | f y ≤ g y}) (fun y hy ↦ h y hy) (isClosed_le hf hg) hp
  have inside (i) : 0 ≤ p.2.2.2.1 i ∧ p.2.2.2.1 i ≤ p.2.2.2.2 i ∧
      p.2.2.2.2 i ≤ p.2.2.1 :=
    ⟨pass (f := fun _ ↦ 0) (g := fun y ↦ y.2.2.2.1 i) (by fun_prop) (by fun_prop)
      (fun y hy ↦ (Certificate.inside hy i).1),
      pass (f := fun y ↦ y.2.2.2.1 i) (g := fun y ↦ y.2.2.2.2 i) (by fun_prop) (by fun_prop)
        (fun y hy ↦ (Certificate.inside hy i).2.1),
      pass (f := fun y ↦ y.2.2.2.2 i) (g := fun y ↦ y.2.2.1) (by fun_prop) (by fun_prop)
        (fun y hy ↦ (Certificate.inside hy i).2.2)⟩
  have lands (i) : 0 ≤ p.2.2.2.1 i + d i ∧ p.2.2.2.2 i + d i ≤ p.2.2.1 :=
    ⟨pass (f := fun _ ↦ 0) (g := fun y ↦ y.2.2.2.1 i + d i) (by fun_prop) (by fun_prop)
      (fun y hy ↦ (Certificate.lands hy i).1),
      pass (f := fun y ↦ y.2.2.2.2 i + d i) (g := fun y ↦ y.2.2.1) (by fun_prop) (by fun_prop)
        (fun y hy ↦ (Certificate.lands hy i).2)⟩
  have pos : 0 < p.2.2.1 := by
    obtain ⟨j, _⟩ := H.cover 0 ⟨le_rfl, H.pos.le⟩
    have hj : d j ≠ 0 := by simpa using he [j] (by simp)
    obtain ⟨h₁, h₂, h₃⟩ := inside j
    obtain ⟨h₄, h₅⟩ := lands j
    by_contra! h
    apply hj
    linarith
  have active (i) (u : Params ι → ℝ) (hu : Continuous u)
      (ha : ∀ y ∈ S, Active m n y.1 (w i) (y.2.1 + u y • v)) :
      Active m n p.1 (w i) (p.2.1 + u p • v) := by
    obtain ⟨B, _, hv⟩ := Sturmian.expand_mixed hN (w i)
    obtain ⟨F, _, hf⟩ := IntervalWalk.exists_word_support hN B
    simp only [← hv, hf, and_self] at ha ⊢
    exact fun z hz ↦ pass (f := fun y ↦ dist (y.2.1 + u y • v) z) (by fun_prop)
      continuous_fst (fun y hy ↦ ha y hy z hz)
  refine ⟨pos, H.ne, inside, ?_, lands, H.shift,
    fun i ↦ active i (fun y ↦ y.2.2.2.1 i) (by fun_prop) (fun _ hy ↦ Certificate.left hy i),
    fun i ↦ active i (fun y ↦ y.2.2.2.2 i) (by fun_prop) (fun _ hy ↦ Certificate.right hy i)⟩
  intro x hx
  let t := x / p.2.2.1
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg hx.1 pos.le, (div_le_one pos).mpr hx.2⟩
  let A (i : ι) := {y : Params ι | t * y.2.2.1 ∈ Icc (y.2.2.2.1 i) (y.2.2.2.2 i)}
  have hc : IsClosed (⋃ i, A i) := by
    apply isClosed_iUnion_of_finite
    intro i
    have h₁ : IsClosed {y : Params ι | y.2.2.2.1 i ≤ t * y.2.2.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h₂ : IsClosed {y : Params ι | t * y.2.2.1 ≤ y.2.2.2.2 i} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h₁.inter h₂
  have hs : S ⊆ ⋃ i, A i := by
    intro y hy
    have hy' := Certificate.pos hy
    exact mem_iUnion.mpr (Certificate.cover hy (t * y.2.2.1)
      ⟨mul_nonneg ht.1 hy'.le, mul_le_of_le_one_left hy'.le ht.2⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (closure_minimal hs hc hp)
  exact ⟨i, by simpa only [A, mem_ofPred_eq, t, div_mul_cancel₀ _ pos.ne'] using hi⟩

/-- Fix only the words, direction and steps. Allow the base, length, ordering,
overlaps and all cuts to vary. A minimum exists and is algebraic. -/
theorem Certificate.minimum (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (he : Escapes d) :
    ∃ R : ℝ, IsAlgebraic ℚ R ∧ (∃ p T l u, Certificate m n R p v T l u d w) ∧
      ∀ s p T l u, Certificate m n s p v T l u d w → R ≤ s := by
  let B := (r + 1 + (r + 1)) / ‖v‖
  let cuts := {u : ι → ℝ | ∀ i, u i ∈ Icc 0 B}
  let K : Set (Params ι) := Icc 0 r ×ˢ closedBall (0 : ℂ) (r + 1) ×ˢ
    Icc 0 B ×ˢ cuts ×ˢ cuts
  have hc : IsCompact cuts := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hk : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (hc.prod hc)))
  have bound {s p T l u} (G : Certificate m n s p v T l u d w) (hs : s ≤ r) :
      (s, p, T, l, u) ∈ K := by
    have hs₀ := zero_lt_one.trans (one_lt_of_infinite (G.infinite_orbit hN he ⟨le_rfl, G.pos.le⟩))
    have hp : ‖p‖ ≤ r + 1 := by
      simpa using (G.norm_le hN he ⟨le_rfl, G.pos.le⟩).trans (add_le_add hs le_rfl)
    have ht : T ≤ B := by
      apply (le_div_iff₀ (norm_pos_iff.mpr G.ne)).mpr
      have h := norm_sub_le (p + T • v) p
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos G.pos] at h
      exact h.trans (add_le_add ((G.norm_le hN he ⟨G.pos.le, le_rfl⟩).trans
        (add_le_add hs le_rfl)) hp)
    refine ⟨⟨hs₀.le, hs⟩, mem_closedBall_zero_iff.mpr hp, ⟨G.pos.le, ht⟩, ?_, ?_⟩
    · exact fun i ↦ ⟨(G.inside i).1, (G.inside i).2.1.trans ((G.inside i).2.2.trans ht)⟩
    · exact fun i ↦ ⟨(G.inside i).1.trans (G.inside i).2.1, (G.inside i).2.2.trans ht⟩
  obtain ⟨⟨R, p, T, l, u⟩, hmem, hmin⟩ :=
    (hk.inter_right (H.closed hN he)).exists_isMinOn ⟨_, bound H le_rfl, H⟩
      continuous_fst.continuousOn
  have G : Certificate m n R p v T l u d w := hmem.2
  have least : ∀ s p T l u, Certificate m n s p v T l u d w → R ≤ s := by
    intro s y Y g h hg
    by_cases hs : s ≤ r
    · exact (isMinOn_iff.mp hmin) _ ⟨bound hg hs, hg⟩
    · exact hmem.1.1.2.trans (le_of_not_ge hs)
  refine ⟨R, ?_, ⟨_, _, _, _, G⟩, least⟩
  by_contra ht
  obtain ⟨D, hD⟩ := exists_real_derivation ht
  obtain ⟨j, _⟩ := G.cover 0 ⟨le_rfl, G.pos.le⟩
  have hj : d j ≠ 0 := by simpa using he [j] (by simp)
  have hr := zero_lt_one.trans (one_lt_of_infinite (G.infinite_orbit hN he ⟨le_rfl, G.pos.le⟩))
  obtain ⟨t, ht, hnew⟩ :=
    (eventually_mem_nhdsWithin.and (G.eventually_descent hN hr D hD j hj)).exists
  exact (sub_lt_self _ (half_pos (show 0 < t from ht))).not_ge (least _ _ _ _ _ hnew)

end TDCSG.CriticalRadius.IntervalTrap
