/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutHull

/-!
# Exact ambiguity of the planar detector

Two partitions of the same known sample can even use different sets of class names.
They have the same table on half-planes exactly when the positive nonsingleton classes
can be matched with their weights and convex hulls preserved.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F I J : Type*} {z : F → ℂ} {p : F → I} {w : I → ℕ} {q : F → J} {v : J → ℕ}

/-- Classes that can contribute to a cut. -/
def Active (p : F → I) (w : I → ℕ) (c : I) : Prop :=
  0 < w c ∧ ∃ i j, i ≠ j ∧ p i = c ∧ p j = c

/-- Match just the positive classes of size at least two. -/
def Match (z : F → ℂ) (p : F → I) (w : I → ℕ) (q : F → J) (v : J → ℕ) : Prop :=
  ∃ e : {c // Active p w c} ≃ {c // Active q v c}, ∀ c : {c // Active p w c},
    w c = v (e c) ∧ convexHull ℝ (z '' {i | p i = c.val}) =
      convexHull ℝ (z '' {i | q i = (e c).val})

variable [Fintype I] [Fintype J]

open Classical in
private theorem sum_active (A : Set F) :
    profile p w A = ∑ c : {c // Active p w c}, cost {k | p k = c.val} (w c) A := by
  unfold profile total
  rw [← Fintype.sum_subtype_add_sum_subtype (Active p w)]
  suffices ∀ c : {c // ¬ Active p w c}, cost {k | p k = c.val} (w c) A = 0 by simp [this]
  intro c
  unfold cost
  split
  · rfl
  next hs =>
    split
    · rfl
    next hd =>
      by_contra hw
      rw [Set.subset_def] at hs
      rw [Set.disjoint_left] at hd
      push Not at hs hd
      obtain ⟨i, hi, hi'⟩ := hs
      obtain ⟨j, hj, hj'⟩ := hd
      exact c.property ⟨Nat.pos_of_ne_zero hw, i, j, fun he ↦ hi' (he ▸ hj'), hi, hj⟩

theorem observe_eq_of_match (h : Match z p w q v) :
    observe z (profile p w) = observe z (profile q v) := by
  classical
  obtain ⟨e, he⟩ := h
  funext A
  obtain ⟨A, t, u, rfl⟩ := A
  simp only [observe, sum_active]
  apply Fintype.sum_equiv e
  intro c
  simp only [cost, subset_above_iff, disjoint_above_iff, (he c).1, (he c).2]

variable [Finite F] (hz : General z) {i j : F}

theorem active_iff (c : I) : Active p w c ↔
    ∃ i j, p i = c ∧ Adj hz (observe z (profile p w)) i j := by
  constructor
  · rintro ⟨hw, i, j, h, hi, hj⟩
    obtain ⟨a, b, ha, e⟩ := exists_forward z h (hi.trans hj.symm)
    exact ⟨a, b, ha.trans hi, (adj_iff hz p w a b).mpr ⟨by rwa [ha, hi], .inl e⟩⟩
  · rintro ⟨i, j, rfl, h⟩
    obtain ⟨hw, he⟩ := (adj_iff hz p w i j).mp h
    refine ⟨hw, i, j, ?_, rfl, (adj_same hz p w h).symm⟩
    exact he.elim (fun e ↦ e.ne) (fun e ↦ e.ne.symm)

/-- The table of pair differences alone suffices. -/
theorem match_of_query_eq
    (hq : query hz (observe z (profile p w)) = query hz (observe z (profile q v))) :
    Match z p w q v := by
  classical
  have h : Adj hz (observe z (profile p w)) = Adj hz (observe z (profile q v)) := by
    funext i j
    rw [Adj, Adj, hq]
  have hcomp : component hz (observe z (profile p w)) = component hz (observe z (profile q v)) := by
    funext i
    rw [component, component, h]
  have pick (c : {c // Active p w c}) := (active_iff hz c.val).mp c.property
  choose a b ha hb using pick
  have hb' (c) : Adj hz (observe z (profile q v)) (a c) (b c) := by rw [← h]; exact hb c
  let f : {c // Active p w c} → {c // Active q v c} := fun c ↦
    ⟨q (a c), (active_iff hz _).mpr ⟨_, _, rfl, hb' c⟩⟩
  have key (c) {i j} (e : Adj hz (observe z (profile p w)) i j) :
      p i = c.val ↔ q i = (f c).val := by
    have e' : Adj hz (observe z (profile q v)) i j := by rwa [← h]
    change p i = _ ↔ q i = q (a c)
    rw [← ha c, ← connected_iff hz p w (hb c) e, ← connected_iff hz q v (hb' c) e', hcomp]
  have hf : Function.Bijective f := by
    constructor
    · intro c d he
      apply Subtype.ext
      rw [← ha c]
      apply (key d (hb c)).mpr
      rw [← he]
    · intro d
      obtain ⟨i, j, hi, he⟩ := (active_iff hz _).mp d.property
      rw [← h] at he
      let c : {c // Active p w c} := ⟨p i, (active_iff hz _).mpr ⟨i, j, rfl, he⟩⟩
      exact ⟨c, Subtype.ext (((key c he).mp rfl).symm.trans hi)⟩
  refine ⟨Equiv.ofBijective f hf, fun c ↦ ?_⟩
  change w c = v (q (a c)) ∧ _ = convexHull ℝ (z '' {i | q i = q (a c)})
  constructor
  · rw [← ha c, ← weight_eq hz p w (hb c), ← weight_eq hz q v (hb' c)]
    simp only [weight, h, hq]
  · rw [← ha c, ← component_hull hz p w (hb c), ← component_hull hz q v (hb' c), hcomp]

include hz in
/-- Complete classification of the information in all half-plane cuts. -/
theorem observe_eq_iff :
    observe z (profile p w) = observe z (profile q v) ↔ Match z p w q v :=
  ⟨fun h ↦ match_of_query_eq hz (congrArg (query hz) h), observe_eq_of_match⟩

/-- The pair differences determine the complete half-plane table. -/
theorem observe_eq_iff_query_eq :
    observe z (profile p w) = observe z (profile q v) ↔
      query hz (observe z (profile p w)) = query hz (observe z (profile q v)) :=
  ⟨congrArg (query hz), fun h ↦ observe_eq_of_match (match_of_query_eq hz h)⟩

omit [Finite F] in
/-- Moving one mark between overlapping hulls can be invisible on every geometric
cut and detected by singleton and pair tests. Both hull conditions exclude the mark. -/
theorem interior_ambiguity {p' : F → I} {i k : F}
    (ho : ∀ x, x ≠ i → p' x = p x) (hm : p' i ≠ p i)
    (hi : ∀ c, c = p i ∨ c = p' i → z i ∈ convexHull ℝ (z '' {x | p x = c ∧ x ≠ i}))
    (hk : i ≠ k) (hc : p i = p k) (hw : 0 < w (p i)) :
    observe z (profile p w) = observe z (profile p' w) ∧
      diff (profile p' w) ∅ i k < diff (profile p w) ∅ i k := by
  constructor
  · apply observe_total_eq
    intro c
    let s := {x | p x = c ∧ x ≠ i}
    have aux (r : F → I) (hr : ∀ x, x ≠ i → r x = p x) (he : r i = p i ∨ r i = p' i) :
        convexHull ℝ (z '' {x | r x = c}) = convexHull ℝ (z '' s) := by
      apply Set.Subset.antisymm
      · apply convexHull_min _ (convex_convexHull _ _)
        rintro _ ⟨x, (hx : r x = c), rfl⟩
        by_cases h : x = i
        · subst x
          exact hi c (by rwa [← hx])
        · exact subset_convexHull ℝ _ ⟨x, ⟨(hr x h).symm.trans hx, h⟩, rfl⟩
      · apply convexHull_mono
        apply Set.image_mono
        exact fun x hx ↦ (hr x hx.2).trans hx.1
    exact (aux p (fun _ _ ↦ rfl) (.inl rfl)).trans (aux p' ho (.inr rfl)).symm
  · have hne : p' i ≠ p' k := by rwa [ho k hk.symm, ← hc]
    simp only [diff_empty p' w hk, hne, ite_false]
    exact (diff_empty_pos p w hk).mpr ⟨hc, hw⟩

end

end TDCSG.Tensor.PolygonCut
