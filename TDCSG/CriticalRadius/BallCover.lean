/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Attainment
public import TDCSG.CriticalRadius.ThreeReflections
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Finite ball covers for the four-move graph

On a compact region, every component is finite if and only if every component based on the
frontier is finite. Equivalently, the frontier admits a finite ball cover whose centers have
finite reachable sets in the region enlarged by the corresponding ball radii.
-/

@[expose] public section

open Complex Metric Polynomial Relation Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.ThreeReflections

open FoldedWalk (zeta)

/-- The points at distance at most `δ` from some point of `P`. -/
def closedNeighborhood (P : Set ℂ) (δ : ℝ) : Set ℂ := {y | ∃ p ∈ P, dist y p ≤ δ}

private theorem closedNeighborhood_subset_cthickening (P : Set ℂ) (δ : ℝ) :
    closedNeighborhood P δ ⊆ cthickening δ P := by
  rintro y ⟨p, hp, hyp⟩
  exact mem_cthickening_of_dist_le y p δ P hp hyp

-- Roots of order `2 * n` include both signs of every root of order `n`.
private def displacements (n : ℕ) (d : ℂ) : Set ℂ :=
  {v | ∃ u : ℂ, u ^ (2 * n) = 1 ∧ (v = u * d ∨ v = u * conj d)}

private theorem finite_displacements {n : ℕ} (hn : n ≠ 0) (d : ℂ) :
    (displacements n d).Finite := by
  let U : Set ℂ := (nthRootsFinset (2 * n) (1 : ℂ) : Set ℂ)
  have hU : U.Finite := Finset.finite_toSet _
  refine ((hU.image fun u ↦ u * d).union (hU.image fun u ↦ u * conj d)).subset ?_
  rintro v ⟨u, hu, rfl | rfl⟩
  all_goals
    have huU : u ∈ U := (mem_nthRootsFinset (by omega) _).2 hu
  · exact Or.inl (mem_image_of_mem _ huU)
  · exact Or.inr (mem_image_of_mem _ huU)

private theorem norm_eq_of_mem_displacements {n : ℕ} (hn : n ≠ 0) {d v : ℂ}
    (hv : v ∈ displacements n d) : ‖v‖ = ‖d‖ := by
  obtain ⟨u, hu, h⟩ := hv
  have hunorm : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg u) zero_le_one (by omega : 2 * n ≠ 0)).1
    rw [← norm_pow, hu, norm_one, one_pow]
  rcases h with rfl | rfl <;> simp [hunorm]

private theorem neg_mem_displacements {n : ℕ} {d v : ℂ} (h : v ∈ displacements n d) :
    -v ∈ displacements n d := by
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨-u, ?_, ?_⟩
  · rwa [pow_mul, neg_sq, ← pow_mul]
  · simpa only [neg_mul, neg_inj] using hv

private theorem conj_mem_displacements {n : ℕ} {d v : ℂ} (h : v ∈ displacements n d) :
    conj v ∈ displacements n d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  all_goals
    have hu' : (conj u) ^ (2 * n) = 1 := by rw [← map_pow, hu, map_one]
  · exact ⟨conj u, hu', .inr (map_mul _ _ _)⟩
  · exact ⟨conj u, hu', .inl (by rw [map_mul, conj_conj])⟩

private theorem zeta_mul_mem_displacements {n : ℕ} (hn : n ≠ 0) {d v : ℂ}
    (h : v ∈ displacements n d) : zeta n * v ∈ displacements n d := by
  obtain ⟨u, hu, hv⟩ := h
  have hpow : zeta n ^ (2 * n) = 1 := by
    rw [Nat.mul_comm, pow_mul, FoldedWalk.zeta_pow_order hn, one_pow]
  refine ⟨zeta n * u, by rw [mul_pow, hpow, hu, one_mul], ?_⟩
  rcases hv with rfl | rfl
  · exact .inl (mul_assoc _ _ _).symm
  · exact .inr (mul_assoc _ _ _).symm

private theorem exists_fourStep_displacement {n : ℕ} (hn : n ≠ 0) {d x a y : ℂ}
    (h : FourStep n x y) (hd : x - a ∈ displacements n d) :
    ∃ b, FourStep n a b ∧ y - b ∈ displacements n d := by
  rcases h with (rfl | rfl | rfl) | rfl
  · refine ⟨A a, .inl (.inl rfl), ?_⟩
    rw [show A x - A a = -conj (x - a) by simp only [A, map_sub]; ring]
    exact neg_mem_displacements (conj_mem_displacements hd)
  · refine ⟨B n a, .inl (.inr (.inl rfl)), ?_⟩
    simpa only [B, map_sub, mul_sub] using zeta_mul_mem_displacements hn (conj_mem_displacements hd)
  · exact ⟨C a, .inl (.inr (.inr rfl)), by simpa only [C, map_sub] using conj_mem_displacements hd⟩
  · refine ⟨D a, .inr rfl, ?_⟩
    rw [show D x - D a = -(x - a) by unfold D; ring]
    exact neg_mem_displacements hd

/-- A finite set closed under moves into the enlarged region proves finiteness at every
point of the region within distance `δ` of that set. -/
theorem finite_reachOn_of_trap {n : ℕ} (hn : n ≠ 0) {P S : Set ℂ} {δ : ℝ} {z : ℂ}
    (hS : S.Finite) (hzS : z ∈ closedNeighborhood S δ)
    (hstep : ∀ ⦃x y⦄, x ∈ S → FourStep n x y → y ∈ closedNeighborhood P δ → y ∈ S) :
    {y | ReachOn P (FourStep n) z y}.Finite := by
  obtain ⟨a, ha, hza⟩ := hzS
  refine ((hS.prod (finite_displacements hn (z - a))).image fun t ↦ t.1 + t.2).subset ?_
  intro y hy
  have hlift : ∃ b ∈ S, y - b ∈ displacements n (z - a) := by
    change ReachOn P (FourStep n) z y at hy
    induction hy with
    | refl => exact ⟨a, ha, 1, one_pow _, .inl (one_mul _).symm⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b, hb, hd⟩ := ih
      obtain ⟨c, hbc, hc⟩ := exists_fourStep_displacement hn hxy.2.2 hd
      have hcy : dist c y ≤ δ := by
        rw [dist_comm c, dist_eq_norm, norm_eq_of_mem_displacements hn hc, ← dist_eq_norm]
        exact hza
      exact ⟨c, hstep hb hbc ⟨_, hxy.2.1, hcy⟩, hc⟩
  obtain ⟨b, hb, hd⟩ := hlift
  exact ⟨(b, y - b), ⟨hb, hd⟩, by simp⟩

/-- A finite reachable set in the enlarged region certifies the closed ball around its start. -/
theorem finite_reachOn_of_mem_closedBall {n : ℕ} (hn : n ≠ 0) {P : Set ℂ} {δ : ℝ} {a z : ℂ}
    (ha : {y | ReachOn (closedNeighborhood P δ) (FourStep n) a y}.Finite)
    (hz : z ∈ P) (hza : z ∈ closedBall a δ) : {y | ReachOn P (FourStep n) z y}.Finite := by
  have hdist := mem_closedBall.1 hza
  have haP : a ∈ closedNeighborhood P δ := ⟨z, hz, dist_comm z a ▸ hdist⟩
  refine finite_reachOn_of_trap hn ha ⟨a, .refl, hdist⟩ fun x y hx hxy hy ↦ ?_
  exact hx.tail ⟨ReachOn.mem hx haP, hy, hxy⟩

/-- Finiteness at a start in a closed region persists in a positive enlargement. -/
theorem exists_pos_finite_reachOn_closedNeighborhood {n : ℕ} {P : Set ℂ} (hP : IsClosed P)
    {a : ℂ} (haP : a ∈ P) (ha : {y | ReachOn P (FourStep n) a y}.Finite) :
    ∃ δ > 0, {y | ReachOn (closedNeighborhood P δ) (FourStep n) a y}.Finite := by
  let S := {y | ReachOn P (FourStep n) a y}
  let T := (⋃ x ∈ S, {y | FourStep n x y}) \ P
  have hT : T.Finite := (ha.biUnion fun x _ ↦ finite_fourStep_neighbors n x).sdiff
  have hTP : Disjoint T P := disjoint_sdiff_left
  obtain ⟨δ, hδ, hsep⟩ := hTP.exists_cthickenings hT.isCompact hP
  refine ⟨δ, hδ, ha.subset ?_⟩
  intro y hy
  change ReachOn (closedNeighborhood P δ) (FourStep n) a y at hy
  induction hy with
  | refl => exact .refl
  | @tail x y _ hxy hx =>
    by_cases hy : y ∈ P
    · exact hx.tail ⟨ReachOn.mem hx haP, hy, hxy.2.2⟩
    · have hyT : y ∈ T := ⟨mem_iUnion₂.2 ⟨x, hx, hxy.2.2⟩, hy⟩
      exact (disjoint_left.1 hsep (self_subset_cthickening T hyT)
        (closedNeighborhood_subset_cthickening P δ hxy.2.1)).elim

/-- The points of a closed region with infinite components form a closed set. -/
theorem isClosed_setOf_infinite_reachOn {n : ℕ} (hn : n ≠ 0) {P : Set ℂ} (hP : IsClosed P) :
    IsClosed {z ∈ P | {y | ReachOn P (FourStep n) z y}.Infinite} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro a ha
  by_cases haP : a ∈ P
  · have haf : {y | ReachOn P (FourStep n) a y}.Finite := by
      by_contra h
      exact ha ⟨haP, h⟩
    obtain ⟨δ, hδ, hfin⟩ := exists_pos_finite_reachOn_closedNeighborhood hP haP haf
    exact ⟨δ, hδ, fun _ hz hK ↦ hK.2
      (finite_reachOn_of_mem_closedBall hn hfin hK.1 (ball_subset_closedBall hz))⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hP.isOpen_compl a haP
    exact ⟨δ, hδ, fun _ hz hK ↦ hball hz hK.1⟩

private theorem reachOn_fourStep_symm {n : ℕ} {P : Set ℂ} {x y : ℂ}
    (h : ReachOn P (FourStep n) x y) : ReachOn P (FourStep n) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    exact ih.head ⟨hxy.2.1, hxy.1, (fourStep_symmetric n).symm _ _ hxy.2.2⟩

/-- For a compact region, finiteness of all components is equivalent to finiteness of
the components starting on its frontier. -/
theorem forall_finite_reachOn_iff_frontier {n : ℕ} (hn : n ≠ 0) {P : Set ℂ} (hP : IsCompact P) :
    (∀ z ∈ P, {y | ReachOn P (FourStep n) z y}.Finite) ↔
      ∀ z ∈ frontier P, {y | ReachOn P (FourStep n) z y}.Finite := by
  refine ⟨fun h z hz ↦ h z (hP.isClosed.frontier_subset hz), ?_⟩
  intro hfront a ha
  by_contra hfin
  let K := {z ∈ P | {y | ReachOn P (FourStep n) z y}.Infinite}
  have haK : a ∈ K := ⟨ha, hfin⟩
  have hKclosed : IsClosed K := isClosed_setOf_infinite_reachOn hn hP.isClosed
  have hK : IsCompact K := hP.of_isClosed_subset hKclosed fun _ hx ↦ hx.1
  have hKi : K ⊆ interior P := by
    intro x hx
    by_contra hxi
    exact hx.2 (hfront x (hP.isClosed.frontier_eq.symm ▸ ⟨hx.1, hxi⟩))
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open isOpen_interior hKi
  have hneighborhood : closedNeighborhood K δ ⊆ P :=
    (closedNeighborhood_subset_cthickening K δ).trans (hKδ.trans interior_subset)
  have hsat {x y : ℂ} (hx : x ∈ K) (hxy : ReachOn P (FourStep n) x y) : y ∈ K := by
    refine ⟨ReachOn.mem hxy hx.1, fun h ↦ hx.2 (h.subset ?_)⟩
    exact fun _ hz ↦ (reachOn_fourStep_symm hxy).trans hz
  have hKopen : IsOpen K := by
    rw [Metric.isOpen_iff]
    refine fun x hx ↦ ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hdist := (mem_ball.1 hy).le
    have hyP := hneighborhood ⟨x, hx, hdist⟩
    refine ⟨hyP, fun hfiny ↦ hx.2 ?_⟩
    -- A finite component at `y` would be a trap for the component at `x` in `K`.
    have hfinx := finite_reachOn_of_trap (P := K) hn hfiny
      ⟨y, .refl, dist_comm y x ▸ hdist⟩ fun u v hu huv hv ↦
        hu.tail ⟨ReachOn.mem hu hyP, hneighborhood hv, huv⟩
    refine hfinx.subset fun z hz ↦ ?_
    change ReachOn P (FourStep n) x z at hz
    induction hz with
    | refl => exact .refl
    | tail h hstep ih => exact ih.tail ⟨hsat hx h, hsat hx (h.tail hstep), hstep.2.2⟩
  exact hK.ne_univ (IsClopen.eq_univ ⟨hKclosed, hKopen⟩ ⟨a, haK⟩)

/-- A finite cover of `Q` by open balls whose centers have finite reachable sets in `P`
enlarged by the corresponding radii. -/
def FiniteBallCover (n : ℕ) (P Q : Set ℂ) : Prop :=
  ∃ t : Finset (ℂ × ℝ),
    (∀ b ∈ t, 0 < b.2 ∧ {y | ReachOn (closedNeighborhood P b.2) (FourStep n) b.1 y}.Finite) ∧
      Q ⊆ ⋃ b ∈ t, ball b.1 b.2

/-- A finite ball cover certifies every component based in the covered part of the region. -/
theorem FiniteBallCover.finite_reachOn {n : ℕ} (hn : n ≠ 0) {P Q : Set ℂ}
    (h : FiniteBallCover n P Q) {z : ℂ} (hz : z ∈ P) (hzQ : z ∈ Q) :
    {y | ReachOn P (FourStep n) z y}.Finite := by
  obtain ⟨t, ht, hcover⟩ := h
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (hcover hzQ)
  exact finite_reachOn_of_mem_closedBall hn (ht b hb).2 hz (ball_subset_closedBall hzb)

/-- A compact subset of a closed region admits a finite ball cover exactly when every
component based in that subset is finite. -/
theorem forall_finite_reachOn_iff_finiteBallCover {n : ℕ} (hn : n ≠ 0) {P Q : Set ℂ}
    (hP : IsClosed P) (hQ : IsCompact Q) (hQP : Q ⊆ P) :
    (∀ z ∈ Q, {y | ReachOn P (FourStep n) z y}.Finite) ↔ FiniteBallCover n P Q := by
  classical
  refine ⟨?_, fun h z hz ↦ h.finite_reachOn hn (hQP hz) hz⟩
  intro h
  choose δ hδ hfin using fun q : Q ↦
    exists_pos_finite_reachOn_closedNeighborhood hP (hQP q.2) (h q.1 q.2)
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun q : Q ↦ ball q.1 (δ q))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hδ ⟨z, hz⟩)⟩)
  let f (q : Q) : ℂ × ℝ := (q.1, δ q)
  refine ⟨t.image f, ?_, ?_⟩
  · intro b hb
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨hδ q, hfin q⟩
  · intro z hz
    obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨f q, Finset.mem_image_of_mem _ hqt, hq⟩

/-- A compact region has only finite components exactly when its frontier admits a
finite ball cover. -/
theorem forall_finite_reachOn_iff_frontier_finiteBallCover {n : ℕ} (hn : n ≠ 0)
    {P : Set ℂ} (hP : IsCompact P) :
    (∀ z ∈ P, {y | ReachOn P (FourStep n) z y}.Finite) ↔ FiniteBallCover n P (frontier P) := by
  have hsub := hP.isClosed.frontier_subset
  have hfront := hP.of_isClosed_subset isClosed_frontier hsub
  exact (forall_finite_reachOn_iff_frontier hn hP).trans
    (forall_finite_reachOn_iff_finiteBallCover hn hP.isClosed hfront hsub)

/-- The intersection of the three normalized disks is compact. -/
theorem isCompact_region (n : ℕ) (r : ℝ) : IsCompact (region n r) := by
  refine (isCompact_closedBall (0 : ℂ) (r / 2)).of_isClosed_subset ?_ ?_
  · have h0 : IsClosed {z : ℂ | ‖z‖ ≤ r / 2} := isClosed_le continuous_norm continuous_const
    have h1 (a : ℂ) : IsClosed {z : ℂ | ‖a - z‖ ≤ r / 2} :=
      isClosed_le (continuous_const.sub continuous_id).norm continuous_const
    exact (h0.inter (h1 1)).inter (h1 (zeta n))
  · intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hz.1.1

/-- A finite ball cover of the frontier of the three-disk region gives a strict lower bound
for an attained critical radius. -/
theorem lt_criticalRadius_of_frontier_finiteBallCover {n : ℕ} (hn : n ≠ 0)
    (hne : (infiniteRadii n).Nonempty) {r : ℝ}
    (h : FiniteBallCover n (region n r) (frontier (region n r))) : r < criticalRadius n := by
  by_contra! hr
  have hr' := mem_infiniteRadii_of_le hr (criticalRadius_mem_infiniteRadii hne)
  obtain ⟨z, hz, hinfz⟩ := (infinite_GG_iff_fourStep hn r).1 (mem_infiniteRadii.1 hr')
  have hfin := (forall_finite_reachOn_iff_frontier_finiteBallCover hn (isCompact_region n r)).2 h
  exact hinfz (hfin z hz)

end TDCSG.CriticalRadius.ThreeReflections
