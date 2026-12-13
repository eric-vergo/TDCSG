/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarCodeEdges
public import TDCSG.Walls.SwitchLength
import Mathlib.Algebra.Order.Chebyshev
import all TDCSG.Walls.StarCode
import TDCSG.Walls.PentagridTiling
import TDCSG.Walls.PentagridWalk

/-!
# Shortest walks on a one-sided Penrose graph

For vertices with normalized integer labels `a,b`, the minimum number of edges is
`switchLength (a - b) = ∑ i, (a i - b i).natAbs`. For Euclidean distance
`d = ‖proj a - proj b‖` this length `m` satisfies `d ≤ m` and `m² ≤ 2d² + 81`.
Normalization means the weight is in `{1,2,3,4}`.
-/

@[expose] public section

open Set Metric

namespace TDCSG.Five.Label

/-- A vertex label on one of the four positive weight levels. -/
def PenroseLabel (k : ℕ) (a : Label) : Prop :=
  0 < weight a ∧ weight a < 5 ∧ proj a ∈ penroseSide k

/-- A walk of the indicated number of unit edges in a one-sided vertex set. -/
inductive PenroseWalk (k : ℕ) : ℕ → ℂ → ℂ → Prop
  /-- A vertex is joined to itself in zero steps. -/
  | nil {x : ℂ} (hx : x ∈ penroseSide k) : PenroseWalk k 0 x x
  /-- Prepend one edge at the initial vertex. -/
  | cons {m : ℕ} {x y z : ℂ} (h : PenroseEdge k x y) (p : PenroseWalk k m y z) :
      PenroseWalk k (m + 1) x z

variable {k : ℕ} {a b : Label}

/-- Every physical vertex admits a normalized label. -/
theorem exists_penroseLabel {x : ℂ} (hx : x ∈ penroseSide k) :
    ∃ a, PenroseLabel k a ∧ proj a = x := by
  obtain ⟨a, rfl, h, h', -⟩ := exists_label_of_penroseSide hx
  exact ⟨a, ⟨h, h', hx⟩, rfl⟩

private theorem PenroseLabel.inj (ha : PenroseLabel k a) (hb : PenroseLabel k b)
    (he : proj a = proj b) : a = b :=
  starCode_injOn ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ (starCode_eq_iff.mpr he)

private theorem PenroseLabel.unit (ha : PenroseLabel k a) (hb : PenroseLabel k b)
    {i : Fin 5} (he : proj b = proj a + dir i) : b = a + basis i := by
  have hp : proj (b - (a + basis i)) = 0 := by rw [map_sub, map_add, proj_basis, he, sub_self]
  obtain ⟨m, hm⟩ := (proj_zero_iff_const _).mp hp
  have hw := congrArg weight (show b - (a + basis i) = (fun _ ↦ m : Label) from funext hm)
  simp [weight_apply (fun _ ↦ m : Label)] at hw
  obtain ⟨ha₁, ha₂, -⟩ := ha
  obtain ⟨hb₁, hb₂, -⟩ := hb
  apply eq_of_weight_proj
  · rw [map_add, weight_basis]
    omega
  · rw [map_add, proj_basis, he]

private theorem unit_length (h : ∃ i, b = a + basis i ∨ a = b + basis i) :
    switchLength (a - b) = 1 := by
  obtain ⟨i, rfl | rfl⟩ := h <;> simp

/-- Every physical walk has at least the coordinate distance in edges. -/
theorem PenroseWalk.lower {m : ℕ} (h : PenroseWalk k m (proj a) (proj b))
    (ha : PenroseLabel k a) (hb : PenroseLabel k b) : switchLength (a - b) ≤ m := by
  induction m generalizing a with
  | zero =>
    have he : proj a = proj b := by
      generalize proj a = x, proj b = y at h ⊢
      cases h
      rfl
    simp [ha.inj hb he]
  | succ m ih =>
    obtain ⟨x, hx, hp⟩ : ∃ x, PenroseEdge k (proj a) x ∧ PenroseWalk k m x (proj b) := by
      generalize proj a = u, proj b = v at h ⊢
      cases h with
      | cons hx hp => exact ⟨_, hx, hp⟩
    obtain ⟨c, hc, rfl⟩ := exists_penroseLabel hx.2.1
    obtain ⟨i, hi⟩ := hx.2.2
    have he : switchLength (a - c) = 1 :=
      unit_length ⟨i, hi.imp (ha.unit hc) (hc.unit ha)⟩
    have hle := switchLength_add_le (a - c) (c - b)
    rw [sub_add_sub_cancel, he] at hle
    have := ih hp hc
    omega

private theorem gridHeight_between {u x y z : ℂ} (hz : z ∈ segment ℝ x y) (i : Fin 5) :
    gridHeight u z i ∈ uIcc (gridHeight u x i) (gridHeight u y i) := by
  obtain ⟨p, q, hp, hq, he, rfl⟩ := hz
  have h : gridHeight u (p • x + q • y) i =
      p • gridHeight u x i + q • gridHeight u y i := by
    simp only [gridHeight, add_mul, smul_mul_assoc, Complex.add_re, Complex.smul_re, smul_eq_mul]
    linear_combination (2 / 5 * (u * starRingEnd ℂ (dir (i + i))).re) * he
  rw [h]
  exact convex_uIcc _ _ left_mem_uIcc right_mem_uIcc hp hq he

private theorem first_unit {u x y : ℂ} (hx : GridCell u x a) (hy : GridCell u y b)
    (hne : a ≠ b) : ∃ c, (∃ z, GridClosed u z c) ∧
      (∃ i, c = a + basis i ∨ a = c + basis i) ∧
      switchLength (c - b) + 1 = switchLength (a - b) := by
  let R (c d : Label) := ∃ z ∈ segment ℝ x y, GridClosed u z d ∧
    ∃ i, d = c + basis i ∨ c = d + basis i
  have h : Relation.ReflTransGen R a b :=
    gridWalk_segment hx.closed hy.closed fun z hz _ _ _ hd hs ↦ ⟨z, hz, hd, hs⟩
  obtain ⟨c, ⟨z, hz, hc, i, he⟩, -⟩ := h.cases_head.resolve_left hne
  refine ⟨c, ⟨z, hc⟩, ⟨i, he⟩, ?_⟩
  have hcoord (j : Fin 5) :
      (c j - b j).natAbs + (if j = i then 1 else 0) = (a j - b j).natAbs := by
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      have hbetween := mem_uIcc.mp (gridHeight_between (u := u) hz i)
      have ha := hx i
      have hb := hy i
      have hd := hc i
      rcases he with he | he
      · have hci : c i = a i + 1 := by simp [he, basis_apply]
        have hci' : (c i : ℝ) = a i + 1 := by exact_mod_cast hci
        have hlt : (a i : ℝ) < b i := by rcases hbetween with h | h <;> linarith
        have hlt' : a i < b i := by exact_mod_cast hlt
        omega
      · have hci : a i = c i + 1 := by simp [he, basis_apply]
        have hci' : (a i : ℝ) = c i + 1 := by exact_mod_cast hci
        have hlt : (b i : ℝ) < a i := by rcases hbetween with h | h <;> linarith
        have hlt' : b i < a i := by exact_mod_cast hlt
        omega
    · rcases he with he | he <;> simp [he, basis_apply, hji]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hcoord j)
  simpa only [switchLength, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hs

private theorem PenroseLabel.gridCell (ha : PenroseLabel k a) {u : ℂ}
    (hu : GenericShift u) (hp : proj a ∈ penroseWindow u) :
    ∃ x, GridCell u x a := by
  rw [hu.penroseWindow_eq_pentagrid] at hp
  obtain ⟨b, he, x, hx⟩ := hp
  have he' : b = a := starCode_injOn (hu.gridClosed_weight hx.closed) ⟨ha.1, ha.2.1⟩
    (starCode_eq_iff.mpr he)
  exact ⟨x, he' ▸ hx⟩

private theorem PenroseLabel.first_step (ha : PenroseLabel k a) (hb : PenroseLabel k b)
    (hne : a ≠ b) : ∃ c, PenroseLabel k c ∧ PenroseEdge k (proj a) (proj c) ∧
      switchLength (c - b) + 1 = switchLength (a - b) := by
  let B := max ‖proj a‖ ‖proj b‖ + 1
  obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k B
  have hiff {z : ℂ} (hz : ‖z‖ ≤ B) : z ∈ penroseSide k ↔ z ∈ penroseWindow u := by
    have hm : z ∈ closedBall (0 : ℂ) B := by simpa only [mem_closedBall, dist_zero_right] using hz
    simpa only [mem_inter_iff, hm, and_true] using Set.ext_iff.mp he z
  have hA : ‖proj a‖ + 1 ≤ B := add_le_add_left (le_max_left ..) _
  have hB : ‖proj b‖ + 1 ≤ B := add_le_add_left (le_max_right ..) _
  obtain ⟨x, hx⟩ := ha.gridCell hu ((hiff (by linarith : ‖proj a‖ ≤ B)).mp ha.2.2)
  obtain ⟨y, hy⟩ := hb.gridCell hu ((hiff (by linarith : ‖proj b‖ ≤ B)).mp hb.2.2)
  obtain ⟨c, ⟨z, hz⟩, ⟨i, hi⟩, hl⟩ := first_unit hx hy hne
  have hstep : proj c = proj a + dir i ∨ proj a = proj c + dir i :=
    hi.imp (fun h ↦ by rw [h, map_add, proj_basis]) (fun h ↦ by rw [h, map_add, proj_basis])
  have hnorm : ‖proj c‖ ≤ B := by
    rcases hstep with h | h
    · rw [h]
      exact (norm_add_le ..).trans (by rwa [norm_dir])
    · rw [show proj c = proj a - dir i by rw [h, add_sub_cancel_right]]
      exact (norm_sub_le ..).trans (by rwa [norm_dir])
  have hp := (hiff hnorm).mpr (hu.proj_mem_penroseWindow hz)
  obtain ⟨hc, hc'⟩ := hu.gridClosed_weight hz
  exact ⟨c, ⟨hc, hc', hp⟩, ⟨ha.2.2, hp, i, hstep⟩, hl⟩

/-- Each step can be chosen to reduce the sum of coordinate discrepancies by one. -/
theorem PenroseLabel.shortest_walk (ha : PenroseLabel k a) (hb : PenroseLabel k b) :
    PenroseWalk k (switchLength (a - b)) (proj a) (proj b) := by
  suffices ∀ m, switchLength (a - b) = m → PenroseWalk k m (proj a) (proj b) from this _ rfl
  intro m
  induction m generalizing a with
  | zero =>
    intro he
    by_cases hab : a = b
    · subst a; exact .nil hb.2.2
    obtain ⟨_, _, _, hl⟩ := ha.first_step hb hab
    omega
  | succ m ih =>
    intro he
    have hab : a ≠ b := by rintro rfl; simp at he
    obtain ⟨c, hc, hs, hl⟩ := ha.first_step hb hab
    exact .cons hs (ih hc (by omega))

/-- The shortest walk length in the physical graph is exactly the integer coordinate
distance between the normalized lifts. -/
theorem penrose_distance (ha : PenroseLabel k a) (hb : PenroseLabel k b) :
    IsLeast {m | PenroseWalk k m (proj a) (proj b)} (switchLength (a - b)) :=
  ⟨ha.shortest_walk hb, fun _ h ↦ PenroseWalk.lower h ha hb⟩

private theorem PenroseLabel.norm_internal (ha : PenroseLabel k a) : ‖internal a‖ ≤ 3 := by
  obtain ⟨b, hp, hl, hh, hi⟩ := exists_label_of_penroseSide ha.2.2
  have hb : PenroseLabel k b := ⟨hl, hh, by rw [hp]; exact ha.2.2⟩
  rwa [ha.inj hb hp.symm]

private theorem switchLength_real (c : Label) :
    (switchLength c : ℝ) = ∑ i, |(c i : ℝ)| := by
  rw [switchLength, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- The shortest edge count compared with the physical straight-line distance. -/
theorem penrose_distance_bounds (ha : PenroseLabel k a) (hb : PenroseLabel k b) :
    ‖proj a - proj b‖ ≤ (switchLength (a - b) : ℝ) ∧
      (switchLength (a - b) : ℝ) ^ 2 ≤ 2 * ‖proj a - proj b‖ ^ 2 + 81 := by
  rw [← map_sub, switchLength_real]
  constructor
  · rw [proj_apply]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_dir, mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hI : ‖internal (a - b)‖ ≤ 6 := by
    rw [internal_sub]
    exact (norm_sub_le ..).trans (by linarith [ha.norm_internal, hb.norm_internal])
  have hw : |(weight (a - b) : ℝ)| ≤ 3 := by
    rw [map_sub]
    obtain ⟨ha₁, ha₂, -⟩ := ha
    obtain ⟨hb₁, hb₂, -⟩ := hb
    exact_mod_cast (show |weight a - weight b| ≤ 3 by rw [abs_le]; omega)
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i ↦ |((a - b) i : ℝ)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [← parseval_five] at h
  have hw' := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at hw'
  linarith [pow_le_pow_left₀ (norm_nonneg _) hI 2]

end TDCSG.Five.Label

end
