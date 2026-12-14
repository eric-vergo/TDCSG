/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutCycle
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Recovering the convex hull of each visible class

Maximize a linear functional on a connected component of the measured graph. At the
maximizer its two neighbours span a cone containing the whole class, so this maximum is
already global. Separation then identifies the hull. The reverse implication uses convexity
of both sides of a cut, including the closed side on a tie.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F I : Type*} {z : F → ℂ} {p : F → I} {a b i j k : F}

private theorem projection_linear (t : ℝ) : IsLinearMap ℝ (proj t) where
  map_add := by intros; simp [proj]; ring
  map_smul := by intros; simp [proj]; ring

/-- A cut contains the support exactly when its open side contains the hull. -/
theorem subset_above_iff (s : Set F) (t h : ℝ) :
    s ⊆ above z t h ↔ convexHull ℝ (z '' s) ⊆ {x | h < proj t x} := by
  constructor
  · intro hs
    apply convexHull_min _ (convex_halfSpace_gt (projection_linear t) h)
    rintro _ ⟨k, hk, rfl⟩
    exact hs hk
  · exact fun hs k hk ↦ hs (subset_convexHull ℝ _ ⟨k, hk, rfl⟩)

/-- The closed side matters when a mark is on the threshold. -/
theorem disjoint_above_iff (s : Set F) (t h : ℝ) :
    Disjoint s (above z t h) ↔ convexHull ℝ (z '' s) ⊆ {x | proj t x ≤ h} := by
  rw [Set.disjoint_left]
  constructor
  · intro hs
    apply convexHull_min _ (convex_halfSpace_le (projection_linear t) h)
    rintro _ ⟨k, hk, rfl⟩
    exact not_lt.mp (hs hk)
  · exact fun hs k hk hm ↦ not_lt_of_ge (show proj t (z k) ≤ h from
      hs (subset_convexHull ℝ _ ⟨k, hk, rfl⟩)) hm

/-- Reassignment of marks preserving each support hull is invisible. -/
theorem observe_total_eq [Fintype I] {s u : I → Set F} (w : I → ℕ)
    (he : ∀ c, convexHull ℝ (z '' s c) = convexHull ℝ (z '' u c)) :
    observe z (total s w) = observe z (total u w) := by
  classical
  funext A
  obtain ⟨A, t, h, rfl⟩ := A
  apply Finset.sum_congr rfl
  intro c _
  simp only [cost, subset_above_iff, disjoint_above_iff, he]

/-- At an exposed corner the outgoing and incoming rays span the class. -/
private theorem corner_le (hz : General z) (ha : Forward z p a i) (hb : Forward z p i b)
    (f : ℂ →L[ℝ] ℝ) (hfa : f (z a) ≤ f (z i)) (hfb : f (z b) ≤ f (z i))
    (hk : p k = p i) : f (z k) ≤ f (z i) := by
  by_cases he : a = b
  · subst b
    rcases (hb.pair_iff hz).mp ha k hk with rfl | rfl
    · exact le_rfl
    · exact hfa
  have hd := hb.strict hz ha.same ha.ne he
  have hv : turn z i b a • (z k - z i) =
      turn z a i k • (z b - z i) + turn z i b k • (z a - z i) := by
    apply Complex.ext <;> simp [turn] <;> ring
  have hf := congrArg f hv
  simp only [map_smul, map_sub, map_add, smul_eq_mul] at hf
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hd
  rw [hf]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ha.left k (hk.trans ha.same.symm))
    (sub_nonpos.mpr hfb)) (mul_nonpos_of_nonneg_of_nonpos (hb.left k hk) (sub_nonpos.mpr hfa))

variable [Finite F] [Fintype I] (hz : General z) (p : F → I) (w : I → ℕ)

/-- The graph component of a chosen mark. Start at the endpoint of a measured edge. -/
def component (hz : General z) (R : Readings z) (i : F) : Set F :=
  {k | Relation.ReflTransGen (Adj hz R) i k}

theorem component_same (hk : k ∈ component hz (observe z (profile p w)) i) : p k = p i := by
  change Relation.ReflTransGen _ i k at hk
  induction hk with
  | refl => rfl
  | tail _ h ih => exact (adj_same hz p w h).symm.trans ih

theorem component_adj (h : Adj hz (observe z (profile p w)) i j)
    (hk : k ∈ component hz (observe z (profile p w)) i) :
    ∃ l, Adj hz (observe z (profile p w)) k l := by
  cases hk with
  | refl => exact ⟨j, h⟩
  | tail _ e => exact ⟨_, adj_symm hz p w e⟩

/-- Recover the whole hull, even when different class hulls overlap. -/
theorem component_hull (h : Adj hz (observe z (profile p w)) i j) :
    convexHull ℝ (z '' component hz (observe z (profile p w)) i) =
      convexHull ℝ (z '' {k | p k = p i}) := by
  let s := component hz (observe z (profile p w)) i
  have hi : i ∈ s := Relation.ReflTransGen.refl
  apply Set.Subset.antisymm
  · exact convexHull_mono (Set.image_mono (fun _ hk ↦ component_same hz p w hk))
  apply convexHull_min _ (convex_convexHull _ _)
  rintro _ ⟨k, (hk : p k = p i), rfl⟩
  by_contra hout
  obtain ⟨f, t, ht, htk⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    ((s.toFinite.image z).isClosed_convexHull ℝ) hout
  have hs : s.toFinite.toFinset.Nonempty := ⟨i, by simpa using hi⟩
  obtain ⟨m, hm, hmax⟩ := s.toFinite.toFinset.exists_max_image (fun l ↦ f (z l)) hs
  simp only [Set.Finite.mem_toFinset] at hm hmax
  obtain ⟨l, hl⟩ := component_adj hz p w h hm
  obtain ⟨a, b, ha, hb, hn⟩ := neighbours hz p w hl
  have hma : a ∈ s := Relation.ReflTransGen.tail hm ((hn a).mpr (.inl rfl))
  have hmb : b ∈ s := Relation.ReflTransGen.tail hm ((hn b).mpr (.inr rfl))
  have hkm := hk.trans (component_same hz p w hm).symm
  have hle := corner_le hz ha hb f (hmax a hma) (hmax b hmb) hkm
  exact not_lt.mpr hle ((ht _ (subset_convexHull ℝ _ ⟨m, hm, rfl⟩)).trans htk)

/-- A mark that cannot be deleted without changing its class hull. -/
def Vertex (z : F → ℂ) (p : F → I) (i : F) : Prop :=
  z i ∉ convexHull ℝ (z '' {k | p k = p i ∧ k ≠ i})

theorem vertex_of_adj (h : Adj hz (observe z (profile p w)) i j) : Vertex z p i := by
  obtain ⟨_, b, _, hb, _⟩ := neighbours hz p w h
  obtain ⟨t, u, he⟩ := available_union hz hb.ne (s := {b}) (by simp)
  have hi : i ∉ above z t u := by rw [he]; simp [side, hb.ne]
  have hs : {k | p k = p i ∧ k ≠ i} ⊆ above z t u := by
    rw [he]
    rintro k ⟨hk, hki⟩
    by_cases hkb : k = b
    · exact .inr hkb
    exact .inl (hb.strict hz hk hki hkb)
  exact fun hin ↦ hi ((subset_above_iff _ t u).mp hs hin)

/-- All vertices of this class lie in one component. No other marks do. -/
theorem mem_component_iff (h : Adj hz (observe z (profile p w)) i j) :
    k ∈ component hz (observe z (profile p w)) i ↔ p k = p i ∧ Vertex z p k := by
  constructor
  · intro hk
    obtain ⟨_, e⟩ := component_adj hz p w h hk
    exact ⟨component_same hz p w hk, vertex_of_adj hz p w e⟩
  · rintro ⟨hk, hv⟩
    by_contra hn
    have hsub : component hz (observe z (profile p w)) i ⊆ {l | p l = p k ∧ l ≠ k} := by
      intro l hl
      exact ⟨(component_same hz p w hl).trans hk.symm, fun he ↦ hn (he ▸ hl)⟩
    apply hv
    apply convexHull_mono (Set.image_mono hsub)
    rw [component_hull hz p w h]
    exact subset_convexHull ℝ _ ⟨k, hk, rfl⟩

/-- Two endpoints with incident measured edges belong to the same class exactly
when they are connected in the measured graph. -/
theorem connected_iff {l : F} (h : Adj hz (observe z (profile p w)) i j)
    (e : Adj hz (observe z (profile p w)) k l) :
    k ∈ component hz (observe z (profile p w)) i ↔ p k = p i := by
  rw [mem_component_iff hz p w h, and_iff_left (vertex_of_adj hz p w e)]

end

end TDCSG.Tensor.PolygonCut
