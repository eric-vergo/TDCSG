/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridPotential

/-!
# Bounded walks through the pentagrid

Incident labels connect by unit steps at a fixed point. Along a grid segment,
local persistence of the closed-strip constraints joins these walks without
leaving an explicit enlargement of the physical ball.
-/

@[expose] public section

open Filter Topology

namespace TDCSG.Five.Label

/-- An incident grid label with physical projection in the closed ball of radius B. -/
def InGridBall (u : ℂ) (B : ℝ) (a : Label) : Prop :=
  (∃ x, GridClosed u x a) ∧ ‖proj a‖ ≤ B

/-- A unit coordinate step within the prescribed grid ball. -/
def GridNeighbor (u : ℂ) (B : ℝ) (a b : Label) : Prop :=
  InGridBall u B a ∧ InGridBall u B b ∧ ∃ i, b = a + basis i ∨ a = b + basis i

/-- The two middle levels of the open five-dimensional unit cube. -/
def Deep (a : Label) : Prop := weight a = 2 ∨ weight a = 3

/-- A grid step with both endpoints on middle levels. -/
def DeepNeighbor (u : ℂ) (B : ℝ) (a b : Label) : Prop :=
  GridNeighbor u B a b ∧ Deep a ∧ Deep b

/-- All vertices on a nontrivial middle-level walk have incident grid cells. -/
theorem deep_chain_sites {u : ℂ} {B : ℝ} {l : List Label} {a b : Label}
    (h : (a :: b :: l).IsChain (DeepNeighbor u B)) :
    ∀ c ∈ a :: b :: l, (∃ x, GridClosed u x c) ∧ Deep c := by
  induction l generalizing a b with
  | nil =>
      obtain ⟨he, -⟩ := List.isChain_cons_cons.mp h
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨he.1.1.1, he.2.1⟩
      · exact ⟨he.1.2.1.1, he.2.2⟩
  | cons d l ih =>
      obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨he.1.1.1, he.2.1⟩
      · exact ih ht c hc

private theorem incident_walk {u x : ℂ} {r : Label → Label → Prop}
    (hedge : ∀ a b : Label, GridClosed u x a → GridClosed u x b →
      (∃ i, b = a + basis i ∨ a = b + basis i) → r a b)
    (s : Finset (Fin 5)) {a b : Label} (ha : GridClosed u x a) (hb : GridClosed u x b)
    (he : ∀ i, i ∉ s → a i = b i) : Relation.ReflTransGen r a b := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have h : a = b := funext fun i ↦ he i (by simp)
    rw [h]
  | @insert i s _ ih =>
    let c : Label := fun j ↦ if j = i then a j else b j
    have hc : GridClosed u x c := by
      intro j
      unfold c
      split_ifs
      · exact ha j
      · exact hb j
    have h : Relation.ReflTransGen r a c := by
      apply ih hc
      intro j hj
      by_cases hji : j = i
      · simp [c, hji]
      · simpa [c, hji] using he j (by simp [hji, hj])
    rcases lt_trichotomy (a i) (b i) with hi | hi | hi
    · have hl : b i ≤ a i + 1 := by
        exact_mod_cast (show (b i : ℝ) ≤ a i + 1 by linarith [(ha i).2, (hb i).1])
      refine h.tail (hedge _ _ hc hb ⟨i, Or.inl ?_⟩)
      funext j
      by_cases hj : j = i
      · subst j; simp [c, basis_apply]; omega
      · simp [c, basis_apply, hj]
    · have hcb : c = b := by funext j; by_cases hj : j = i <;> simp [c, hj, hi]
      exact hcb ▸ h
    · have hl : a i ≤ b i + 1 := by
        exact_mod_cast (show (a i : ℝ) ≤ b i + 1 by linarith [(hb i).2, (ha i).1])
      refine h.tail (hedge _ _ hc hb ⟨i, Or.inr ?_⟩)
      funext j
      by_cases hj : j = i
      · subst j; simp [c, basis_apply]; omega
      · simp [c, basis_apply, hj]

private theorem isOpen_incident (u : ℂ) (P : Label → Prop) :
    IsOpen {z | ∀ a : Label, GridClosed u z a → P a} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [eventually_gridClosed u x] with z hz a ha
  exact hx a (hz a ha)

/-- Any relation allowing unit steps at each point of a grid segment connects
all endpoint labels. In particular, the walk can stay on that segment. -/
theorem gridWalk_segment {u x y : ℂ} {a b : Label} (ha : GridClosed u x a)
    (hb : GridClosed u y b) {r : Label → Label → Prop}
    (hedge : ∀ z ∈ segment ℝ x y, ∀ c d : Label, GridClosed u z c → GridClosed u z d →
      (∃ i, d = c + basis i ∨ c = d + basis i) → r c d) :
    Relation.ReflTransGen r a b := by
  let P := Relation.ReflTransGen r a
  let U := {z | ∀ c, GridClosed u z c → P c}
  let V := {z | ∀ c, GridClosed u z c → ¬P c}
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hz' _ (gridClosed_ceil u z) (hz _ (gridClosed_ceil u z))
  have hs : segment ℝ x y ⊆ U ∪ V := by
    intro z hz
    by_cases h : ∃ c, GridClosed u z c ∧ P c
    · obtain ⟨c, hc, hp⟩ := h
      exact Or.inl fun d hd ↦ hp.trans (incident_walk (hedge z hz) Finset.univ hc hd
        (by simp))
    · exact Or.inr fun c hc hp ↦ h ⟨c, hc, hp⟩
  rcases (convex_segment (𝕜 := ℝ) x y).isPreconnected.subset_or_subset
    (isOpen_incident u P) (isOpen_incident u (fun c ↦ ¬P c)) hd hs with h | h
  · exact h (right_mem_segment ℝ x y) b hb
  · exact (h (left_mem_segment ℝ x y) a ha .refl).elim

private theorem scaled_bound {u x : ℂ} {a : Label} (ha : GridClosed u x a) {R : ℝ}
    (h : ‖proj a‖ ≤ R) : 5 / 2 * x ∈ Metric.closedBall (0 : ℂ) (R + 5) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have he := norm_le_norm_sub_add (5 / 2 * x) (proj a)
  rw [norm_sub_rev] at he
  linarith [ha.norm_proj_sub_le]

/-- Connecting labels over the straight grid segment costs at most ten units of
additional physical radius, even for singular shifts. -/
theorem gridWalk {u : ℂ} {R : ℝ} {a b : Label} (ha : InGridBall u R a) (hb : InGridBall u R b) :
    Relation.ReflTransGen (GridNeighbor u (R + 10)) a b := by
  obtain ⟨⟨x, hx⟩, hp⟩ := ha
  obtain ⟨⟨y, hy⟩, hq⟩ := hb
  apply gridWalk_segment hx hy
  intro z hz c d hc hd he
  have hseg : Convex ℝ {z : ℂ | 5 / 2 * z ∈ Metric.closedBall (0 : ℂ) (R + 5)} :=
    (convex_closedBall _ _).linear_preimage (LinearMap.mul ℝ ℂ (5 / 2))
  have hz' : 5 / 2 * z ∈ Metric.closedBall (0 : ℂ) (R + 5) :=
    hseg.segment_subset (scaled_bound hx hp) (scaled_bound hy hq) hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz'
  have h {e : Label} (he : GridClosed u z e) : InGridBall u (R + 10) e :=
    ⟨⟨z, he⟩, by linarith [norm_le_norm_sub_add (proj e) (5 / 2 * z), he.norm_proj_sub_le]⟩
  exact ⟨h hc, h hd, he⟩

end TDCSG.Five.Label

end
