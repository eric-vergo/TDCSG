/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutExample
public import TDCSG.Tensor.PolygonCutStrip
public import TDCSG.Tensor.Taylor

/-!
# Class polygons of the order-ten Taylor tensor

The detector has access only to the ranks of half-plane flattenings of one fixed sample.
At depth ten it recovers the hull and strict return order of every nonsingleton component.
-/

@[expose] public section

open TDCSG.Continuation TDCSG.Supercritical.GoldenIsotropy

namespace TDCSG.Tensor.PolygonCut

noncomputable section

open Taylor

variable {F : Type*} [Fintype F] (r : ℝ) (z : F → ℂ) (D : ℕ)

open Classical in
/-- Read the base-eleven exponent directly from the Taylor matrix rank. -/
def exponent (A : Set F) : ℕ := Nat.log 11 (flatten (tensor r z D) A).rank

/-- Only ranks for the half-planes of this same fixed sample. -/
def taylor : Readings z := observe z (exponent r z D)

open Classical in
theorem exponent_eq (hs : ∀ i, z i ∈ earlierCore r) :
    exponent r z D = profile (classOf r z) (fun c ↦ D / period r z c) := by
  funext A
  rw [exponent, rank_tensor r z D hs, Nat.log_pow (by decide), profile_eq]

open Classical in
theorem taylor_eq (hs : ∀ i, z i ∈ earlierCore r) :
    taylor r z D = observe z (profile (classOf r z) (fun c ↦ D / period r z c)) := by
  rw [taylor, exponent_eq r z D hs]

/-- In the unrestricted model even an interior mark can be tested for connectivity. -/
theorem arbitrary_test (hs : ∀ i, z i ∈ earlierCore r) {i j : F} (h : i ≠ j) :
    0 < diff (exponent r z 10) ∅ i j ↔ Nonempty (Motion 10 r (z i) (z j)) := by
  classical
  rw [exponent_eq r z 10 hs, diff_empty_pos _ _ h, class_eq_iff, period_class r z hs]
  apply and_iff_left
  rcases order_cases r (z i) with he | he | he | he <;> rw [he] <;> decide

/-- After a positive connectivity test, one singleton rank reads the return order
even at a mark in the interior of its class hull. -/
theorem arbitrary_order (hs : ∀ i, z i ∈ earlierCore r) {i j : F} (h : i ≠ j)
    (hc : Nonempty (Motion 10 r (z i) (z j))) :
    10 / exponent r z 10 {i} = order r (z i) := by
  classical
  rw [exponent_eq r z 10 hs, singleton_weight _ _ h ((class_eq_iff r z i j).mpr hc),
    period_class r z hs]
  rcases order_cases r (z i) with he | he | he | he <;> rw [he]

/-- Two parallel boundaries recover the strict successor within each class in the
single chosen projection order. -/
theorem taylor_strip_next (hs : ∀ i, z i ∈ earlierCore r) {t : ℝ}
    (hx : Function.Injective (proj t ∘ z)) {i j : F} (h : proj t (z i) < proj t (z j)) :
    let x := proj t ∘ z
    let H := exponent r z 10
    (H (x ⁻¹' Set.Ioo (x i) (x j)) < H (x ⁻¹' Set.Ico (x i) (x j)) ∧
      H (x ⁻¹' Set.Icc (x i) (x j)) ≤ H (x ⁻¹' Set.Ioc (x i) (x j))) ↔
      Nonempty (Motion 10 r (z j) (z i)) ∧
        ∀ k, x i < x k → x k < x j → ¬ Nonempty (Motion 10 r (z k) (z i)) := by
  classical
  dsimp only
  rw [exponent_eq r z 10 hs, strip_next_iff _ _ hx (i := i) (j := j) h, period_class r z hs]
  simp_rw [ne_eq, class_eq_iff]
  apply and_iff_right
  rcases order_cases r (z i) with he | he | he | he <;> rw [he] <;> decide

variable {z} (hz : General z) {i j : F}

theorem taylor_adj (hs : ∀ i, z i ∈ earlierCore r) :
    Adj hz (taylor r z D) i j ↔ 0 < D / order r (z i) ∧
      (Forward z (classOf r z) i j ∨ Forward z (classOf r z) j i) := by
  rw [taylor_eq r z D hs, adj_iff, period_class r z hs]

/-- A detected edge measures the number of free degrees in its component. -/
theorem taylor_weight (hs : ∀ i, z i ∈ earlierCore r) (h : Adj hz (taylor r z D) i j) :
    weight hz (taylor r z D) i j = D / order r (z i) := by
  classical
  rw [taylor_eq r z D hs] at h ⊢
  rw [weight_eq hz _ _ h, period_class r z hs]

/-- Actual geometric ranks recover the return order on any detected edge. -/
theorem decode_order (hs : ∀ i, z i ∈ earlierCore r) (h : Adj hz (taylor r z 10) i j) :
    10 / weight hz (taylor r z 10) i j = order r (z i) := by
  rw [taylor_weight r 10 hz hs h]
  rcases order_cases r (z i) with he | he | he | he <;> rw [he]

/-- The hull is that of the sampled sites reachable by strict motions. -/
theorem taylor_hull (hs : ∀ i, z i ∈ earlierCore r) (h : Adj hz (taylor r z D) i j) :
    convexHull ℝ (z '' component hz (taylor r z D) i) =
      convexHull ℝ (z '' {k | Nonempty (Motion 10 r (z k) (z i))}) := by
  classical
  rw [taylor_eq r z D hs] at h ⊢
  simp_rw [component_hull hz _ _ h, class_eq_iff]

/-- Every nonsingleton sampled component is represented at depth ten. The input
witness of connectivity need not be on the hull. -/
theorem taylor_visible (hs : ∀ i, z i ∈ earlierCore r) (h : i ≠ j)
    (hc : Nonempty (Motion 10 r (z i) (z j))) :
    ∃ a b, classOf r z a = classOf r z i ∧ Adj hz (taylor r z 10) a b := by
  classical
  rw [taylor_eq r z 10 hs, ← active_iff]
  refine ⟨?_, i, j, h, rfl, ((class_eq_iff r z i j).mpr hc).symm⟩
  change 0 < 10 / period r z (classOf r z i)
  rw [period_class r z hs]
  rcases order_cases r (z i) with he | he | he | he <;> rw [he] <;> decide

open Classical in
include hz in
/-- Compare two radii or depths on the same placed sample. -/
theorem taylor_eq_iff (s : ℝ) (E : ℕ) (hr : ∀ i, z i ∈ earlierCore r)
    (hs : ∀ i, z i ∈ earlierCore s) :
    taylor r z D = taylor s z E ↔
      Match z (classOf r z) (fun c ↦ D / period r z c)
        (classOf s z) (fun c ↦ E / period s z c) := by
  rw [taylor_eq r z D hr, taylor_eq s z E hs, observe_eq_iff hz]

/-- No additional half-plane rank can distinguish two models agreeing on every pair
difference. -/
theorem taylor_eq_iff_query_eq (s : ℝ) (E : ℕ) (hr : ∀ i, z i ∈ earlierCore r)
    (hs : ∀ i, z i ∈ earlierCore s) :
    taylor r z D = taylor s z E ↔ query hz (taylor r z D) = query hz (taylor s z E) := by
  classical
  rw [taylor_eq r z D hr, taylor_eq s z E hs, observe_eq_iff_query_eq hz]

end

end TDCSG.Tensor.PolygonCut
