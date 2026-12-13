/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MandatoryHeights
public import TDCSG.CriticalRadius.RecurrentRay
import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.CriticalRadius.SplitChord
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Physical orbits in the evaluation closure of a recurrent switch ray

A uniformly recurrent switch ray has the same state closure on every tail of every
late-shift limit. Every state in this closure can start such a limit. Consequently
every evaluation in the closure has an infinite physical orbit dense in the common
compact set of evaluations.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Filter Metric Set
open scoped Topology

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c b d : ℕ → ℂ}

/-- Every tail of a late-shift limit of a recurrent ray has the full original state closure. -/
theorem IsSwitchRayLimit.closure_states_tail_eq (hl : IsSwitchRayLimit a c b d)
    (hr : IsRecurrentSwitchRay a c) (p : ℂ) (j : ℕ) :
    closure ((fun i ↦ (p - b i, d i)) '' Ici j) =
      closure (range fun i ↦ (p - a i, c i)) := by
  refine Subset.antisymm ((closure_mono (image_subset_range _ _)).trans
    ((hl.states_subset p 0).trans (closure_mono (image_subset_range _ _)))) ?_
  intro z hz
  refine mem_closure_iff.mpr fun U hU hzU ↦ ?_
  obtain ⟨W, hW, hzW, hWU⟩ := normal_exists_closure_subset isClosed_singleton hU
    (singleton_subset_iff.mpr hzU)
  obtain ⟨B, hB⟩ := hr.bounded_gap_state hW hz (hzW (mem_singleton z))
  let F (k : ℕ) := (fun x : ℕ → ℂ × ℂ ↦ (p - (x (j + k)).1, (x (j + k)).2)) ⁻¹' closure W
  have hclosed : IsClosed (⋃ k ∈ Iic B, F k) :=
    (finite_Iic B).isClosed_biUnion fun k _ ↦ isClosed_closure.preimage
      ((continuous_const.sub (continuous_apply _).fst).prodMk (continuous_apply _).snd)
  have hmem : (fun i ↦ (b i, d i)) ∈ ⋃ k ∈ Iic B, F k := by
    refine closure_minimal ?_ hclosed (hl 0)
    rintro _ ⟨l, -, rfl⟩
    obtain ⟨k, hk, h⟩ := hB (l + j)
    exact mem_iUnion₂.mpr ⟨k, hk, by
      simpa only [F, mem_preimage, switchRayShift, Nat.add_assoc] using subset_closure h⟩
  obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp hmem
  exact ⟨_, hWU hk, j + k, Nat.le_add_right _ _, rfl⟩

/-- On a recurrent ray every state in its closure is approached on every tail. -/
private theorem IsRecurrentSwitchRay.mem_closure_states_tail (hr : IsRecurrentSwitchRay a c)
    {z : ℂ × ℂ} (hz : z ∈ closure (range fun i ↦ (p - a i, c i))) (j : ℕ) :
    z ∈ closure ((fun i ↦ (p - a i, c i)) '' Ici j) := by
  refine mem_closure_iff.mpr fun U hU hzU ↦ ?_
  obtain ⟨_, hB⟩ := hr.bounded_gap_state hU hz hzU
  obtain ⟨k, -, hk⟩ := hB j
  exact ⟨_, hk, j + k, Nat.le_add_right _ _, rfl⟩

/-- Each state in the closure of a recurrent ray is the initial state of some late-shift
limit of that ray. -/
theorem IsSwitchRay.exists_limit_of_mem_stateClosure (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) {z : ℂ × ℂ}
    (hz : z ∈ closure (range fun i ↦ (p - a i, c i))) :
    ∃ b d : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRay n r p b d ∧ (p - b 0, d 0) = z := by
  let f (x : ℕ → ℂ × ℂ) := (p - (x 0).1, (x 0).2)
  have hf : Continuous f := by fun_prop
  let L (j : ℕ) := closure (switchRayShift a c '' Ici j)
  have hc (j : ℕ) : IsCompact (L j) := h.isCompact_closure_shifts.of_isClosed_subset
    isClosed_closure (closure_mono (image_subset_range _ _))
  let T (j : ℕ) := L j ∩ f ⁻¹' {z}
  have hclosed (j : ℕ) : IsClosed (T j) := isClosed_closure.inter
    (isClosed_singleton.preimage hf)
  have hT (j : ℕ) : (T j).Nonempty := by
    have hm : z ∈ f '' L j := by
      refine closure_minimal ?_ ((hc j).image hf).isClosed (hr.mem_closure_states_tail hz j)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨switchRayShift a c i, subset_closure ⟨i, hi, rfl⟩, by simp [f, switchRayShift]⟩
    obtain ⟨x, hx, he⟩ := hm
    exact ⟨x, hx, he⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun j ↦ inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (j.le_succ)))))
    hT ((hc 0).of_isClosed_subset (hclosed 0) inter_subset_left) hclosed
  let b (i : ℕ) := (x i).1
  let d (i : ℕ) := (x i).2
  have hl : IsSwitchRayLimit a c b d := fun j ↦ (mem_iInter.mp hx j).1
  exact ⟨b, d, hl, hl.isSwitchRay hn h, (mem_iInter.mp hx 0).2⟩


/-- The closure of the physical evaluations of the switch states of a ray. -/
@[expose] noncomputable def rayEvaluationClosure (p : ℂ) (a c : ℕ → ℂ) : Set ℂ :=
  closure (range fun i ↦ c i + (p - a i))

/-- The labelled offset states have compact closure. -/
theorem IsSwitchRay.isCompact_stateClosure (h : IsSwitchRay n r p a c) :
    IsCompact (closure (range fun i ↦ (p - a i, c i))) := by
  have hcompact := (isCompact_closedBall (0 : ℂ) r).prod
    ((finite_singleton rightCenter).insert leftCenter).isCompact
  refine hcompact.of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr fun i ↦ ⟨?_, h.center i⟩)
      (isClosed_closedBall.prod ((finite_singleton rightCenter).insert leftCenter).isClosed))
  simpa only [mem_closedBall, dist_zero_right, ← dist_eq_norm] using h.active i

/-- The evaluation closure is the image of the labelled state closure. -/
private theorem IsSwitchRay.evaluationClosure_eq_image (h : IsSwitchRay n r p a c) :
    rayEvaluationClosure p a c = (fun z : ℂ × ℂ ↦ z.2 + z.1) ''
      closure (range fun i ↦ (p - a i, c i)) := by
  let f (z : ℂ × ℂ) := z.2 + z.1
  have hf : Continuous f := continuous_snd.add continuous_fst
  change closure (range fun i ↦ f (p - a i, c i)) =
    f '' closure (range fun i ↦ (p - a i, c i))
  rw [range_comp' f (fun i ↦ (p - a i, c i)), ← closure_image_closure hf,
    (h.isCompact_stateClosure.image hf).isClosed.closure_eq]

/-- The physical evaluations of a switch ray have compact closure. -/
theorem IsSwitchRay.isCompact_evaluationClosure (h : IsSwitchRay n r p a c) :
    IsCompact (rayEvaluationClosure p a c) := by
  rw [h.evaluationClosure_eq_image]
  exact h.isCompact_stateClosure.image (continuous_snd.add continuous_fst)

/-- For each point of the evaluation closure of a recurrent ray, the part of its infinite
physical orbit in that set is dense there. -/
theorem IsRecurrentSwitchRay.infinite_orbit_dense_in_evaluationClosure (hn : n ≠ 0)
    (hr : IsRecurrentSwitchRay a c) (h : IsSwitchRay n r p a c)
    {z : ℂ} (hz : z ∈ rayEvaluationClosure p a c) :
    (orbit n n r r z).Infinite ∧
      rayEvaluationClosure p a c ⊆ closure (rayEvaluationClosure p a c ∩ orbit n n r r z) := by
  rw [h.evaluationClosure_eq_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨b, d, hl, hb, he⟩ := h.exists_limit_of_mem_stateClosure hn hr hx
  have hseed : d 0 + (p - b 0) = x.2 + x.1 := congrArg (fun y : ℂ × ℂ ↦ y.2 + y.1) he
  have hs := hl.closure_states_tail_eq hr p 0
  rw [Ici_zero_eq_univ, image_univ] at hs
  have heq : rayEvaluationClosure p b d = rayEvaluationClosure p a c := by
    rw [hb.evaluationClosure_eq_image, h.evaluationClosure_eq_image, hs]
  change (orbit n n r r (x.2 + x.1)).Infinite ∧
    rayEvaluationClosure p a c ⊆ closure (rayEvaluationClosure p a c ∩ orbit n n r r (x.2 + x.1))
  refine ⟨hseed ▸ hb.infinite_orbit, ?_⟩
  rw [← heq]
  refine closure_mono (range_subset_iff.mpr fun i ↦ ⟨subset_closure (mem_range_self i), ?_⟩)
  exact hseed ▸ hb.eval_mem_orbit i

/-- Only finitely many switch states can evaluate to a prescribed physical point. -/
private theorem IsSwitchRay.finite_evaluation_fiber (h : IsSwitchRay n r p a c) (z : ℂ) :
    {i | c i + (p - a i) = z}.Finite := by
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : C.Finite := (finite_singleton _).insert _
  refine (((hC.image (fun d ↦ p - (z - d))).prod hC).preimage h.injective.injOn).subset ?_
  intro i hi
  refine ⟨⟨c i, h.center i, ?_⟩, h.center i⟩
  change c i + (p - a i) = z at hi
  linear_combination hi

/-- The closure of the evaluations of a recurrent switch ray is perfect. -/
theorem IsRecurrentSwitchRay.perfect_evaluationClosure (hr : IsRecurrentSwitchRay a c)
    (h : IsSwitchRay n r p a c) : Perfect (rayEvaluationClosure p a c) := by
  refine ⟨isClosed_closure, preperfect_iff_nhds.mpr fun z hz U hU ↦ ?_⟩
  obtain ⟨V, hVU, hV, hzV⟩ := _root_.mem_nhds_iff.mp hU
  have hf : Continuous (fun x : ℂ × ℂ ↦ x.2 + (p - x.1)) :=
    continuous_snd.add (continuous_const.sub continuous_fst)
  obtain ⟨_, hB⟩ := hr.bounded_gap_of_continuous hf hV hz hzV
  obtain ⟨j, hj⟩ := (h.finite_evaluation_fiber z).bddAbove
  obtain ⟨k, -, hk⟩ := hB (j + 1)
  refine ⟨_, ⟨hVU hk, subset_closure (mem_range_self _)⟩, fun he ↦ ?_⟩
  exact (Nat.lt_of_succ_le (Nat.le_add_right (j + 1) k)).not_ge (hj he)

private theorem not_countable_of_perfect_nonempty {K : Set ℂ} (hK : Perfect K)
    (hne : K.Nonempty) : ¬ K.Countable := by
  classical
  obtain ⟨f, hf, -, hinj⟩ := hK.exists_nat_bool_injection hne
  intro hcount
  have hc := hcount.mono hf
  let : Countable (range f) := hc.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (range f)
  let e (S : Set ℕ) (j : ℕ) : Bool := decide (j ∈ S)
  have he : Function.Injective e := by
    intro S T hST
    ext j
    exact decide_eq_decide.mp (congrFun hST j)
  exact Function.cantor_injective (fun S ↦ g ⟨f (e S), mem_range_self (e S)⟩)
    (fun _ _ heq ↦ he (hinj (congrArg Subtype.val (hg heq))))

/-- The closure of the evaluations of a recurrent switch ray is uncountable. -/
theorem IsRecurrentSwitchRay.not_countable_evaluationClosure (hr : IsRecurrentSwitchRay a c)
    (h : IsSwitchRay n r p a c) : ¬ (rayEvaluationClosure p a c).Countable :=
  not_countable_of_perfect_nonempty (hr.perfect_evaluationClosure h) (range_nonempty _).closure

/-- The physical orbit of any seed at nonzero order is countable. -/
theorem countable_physical_orbit (hn : n ≠ 0) (r : ℝ) (z : ℂ) :
    (orbit n n r r z).Countable := by
  rw [← image_reachableFrames_eq_orbit hn]
  let A : Set ℂ := {x | IsAlgebraic ℚ x}
  have hA : A.Countable := Algebraic.countable ℚ ℂ
  have hsub : reachableFrames n r z ⊆ A ×ˢ A := fun f hf ↦
    ⟨isAlgebraic_of_pow_eq_one hn (ReachableFrame.pow_fst_eq_one hf hn),
      ReachableFrame.isAlgebraic_snd hf hn⟩
  exact ((hA.prod hA).mono hsub).image _

/-- Uncountably many distinct infinite physical orbits meet the evaluation closure of a
recurrent ray. Each orbit has the whole evaluation set in its closure. -/
theorem IsRecurrentSwitchRay.not_countable_orbit_image (hn : n ≠ 0)
    (hr : IsRecurrentSwitchRay a c) (h : IsSwitchRay n r p a c) :
    ¬ (orbit n n r r '' rayEvaluationClosure p a c).Countable := by
  intro hc
  have hU : (⋃ O ∈ orbit n n r r '' rayEvaluationClosure p a c, O).Countable := by
    refine hc.biUnion fun _ hO ↦ ?_
    obtain ⟨z, -, rfl⟩ := hO
    exact countable_physical_orbit hn r z
  apply hr.not_countable_evaluationClosure h (hU.mono fun z hz ↦ ?_)
  exact mem_iUnion₂.mpr ⟨orbit n n r r z, ⟨z, hz, rfl⟩, mem_orbit_self _ _ _ _ _⟩

/-- An infinite switch walk contains an injective ray on its visited switch states. -/
private theorem exists_switch_ray_in_range (hn : n ≠ 0) (hinf : (range a).Infinite)
    (hc : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (ha : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * Real.pi * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n r p a' c' ∧
      range (fun i ↦ (a' i, c' i)) ⊆ range (fun i ↦ (a i, c i)) := by
  obtain ⟨a', c', hinj, hsub, hstep'⟩ := exists_injective_switch_walk_in_range hn hinf hc ha hstep
  refine ⟨a', c', ⟨hinj, ?_, ?_, hstep'⟩, hsub⟩
  · intro i
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    have he : c j = c' i := congrArg Prod.snd hj
    exact he ▸ hc j
  · intro i
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    have he : a j = a' i := congrArg Prod.fst hj
    exact he ▸ ha j

/-- An infinite full orbit has uncountably many accumulation points in the open disks. -/
theorem not_countable_orbitClosure_inter_open_disks (hn : n ≠ 0) {x : ℂ}
    (hx : (orbit n n r r x).Infinite) :
    ¬ (closure (orbit n n r r x) ∩ (ball leftCenter r ∪ ball rightCenter r)).Countable := by
  obtain ⟨a, c, hzero, hinf, hc, ha, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  have hmem (i : ℕ) : c i + (x - a i) ∈ orbit n n r r x := by
    induction i with
    | zero =>
      rw [hzero, add_sub_cancel]
      exact mem_orbit_self _ _ _ _ _
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      rw [← orbit_eq_of_mem ih]
      exact CosetWalk.switch_eval_mem_orbit (hc i) (hc (i + 1)) (ha i) (ha (i + 1)) hk
  obtain ⟨a', c', h, hsub⟩ := exists_switch_ray_in_range hn hinf hc ha hstep
  obtain ⟨b, d, hb, hl, hr⟩ := h.exists_recurrent hn
  have hK : rayEvaluationClosure x b d ⊆ closure (orbit n n r r x) := by
    have hf : Continuous (fun y : ℂ × ℂ ↦ y.2 + (x - y.1)) :=
      continuous_snd.add (continuous_const.sub continuous_fst)
    refine (hl.closure_subset hf 0).trans (closure_mono ?_)
    rintro _ ⟨i, -, rfl⟩
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    have he : c j + (x - a j) = c' i + (x - a' i) :=
      congrArg (fun y : ℂ × ℂ ↦ y.2 + (x - y.1)) hj
    change c' i + (x - a' i) ∈ orbit n n r r x
    exact he ▸ hmem j
  let K := rayEvaluationClosure x b d
  let U := ball leftCenter r ∪ ball rightCenter r
  obtain ⟨j, hj⟩ := hb.exists_strict_tail
  let z := d j + (x - b j)
  have hzK : z ∈ K := subset_closure (mem_range_self j)
  have hzBall : z ∈ ball (d j) r := by
    simpa only [z, mem_ball, dist_eq_norm, add_sub_cancel_left] using hj j le_rfl
  have hzU : z ∈ U := by
    rcases hb.center j with hleft | hright
    · exact Or.inl (hleft ▸ hzBall)
    · exact Or.inr ((mem_singleton_iff.mp hright) ▸ hzBall)
  obtain ⟨W, hW, hzW, hWU⟩ := normal_exists_closure_subset isClosed_singleton
    (isOpen_ball.union isOpen_ball) (singleton_subset_iff.mpr hzU)
  have hperf : Perfect (closure (W ∩ K)) :=
    ((hr.perfect_evaluationClosure hb).acc.open_inter hW).perfect_closure
  have hne : (closure (W ∩ K)).Nonempty :=
    (show (W ∩ K).Nonempty from ⟨z, hzW (mem_singleton z), hzK⟩).closure
  have hsubK : closure (W ∩ K) ⊆ closure (orbit n n r r x) ∩ U :=
    subset_inter (closure_minimal (inter_subset_right.trans hK) isClosed_closure)
      ((closure_mono inter_subset_left).trans hWU)
  exact fun hc ↦ not_countable_of_perfect_nonempty hperf hne (hc.mono hsubK)

/-- At every supercritical radius, a ball of seeds has uncountable strict orbit closure
inside the union of the two open disks. -/
theorem exists_ball_uncountable_strictOrbitClosure (hn : (infiniteRadii n).Nonempty) {s : ℝ}
    (_hs : criticalRadius n < s) :
    ∃ z : ℂ, ∀ x ∈ ball z (s - criticalRadius n),
      x ∈ ball leftCenter s ∪ ball rightCenter s ∧
      ¬ (closure (strictOrbit n s x) ∩ (ball leftCenter s ∪ ball rightCenter s)).Countable := by
  have hn₀ := order_ne_zero_of_nonempty hn
  obtain ⟨p, a, c, hinf, hc, ha, hstep⟩ := exists_infinite_switch_walk_criticalRadius hn
  obtain ⟨a', c', h, -⟩ := exists_switch_ray_in_range hn₀ hinf hc ha hstep
  obtain ⟨b, d, hb, -, hr⟩ := h.exists_recurrent hn₀
  let z := d 0 + (p - b 0)
  refine ⟨z, fun x hx ↦ ?_⟩
  let q := p + (x - z)
  let t := criticalRadius n + dist x z
  have ht : t < s := by
    have hdist := mem_ball.mp hx
    dsimp only [t]
    linarith only [hdist]
  have hq : IsSwitchRay n t q b d := by
    refine ⟨hb.injective, hb.center, fun i ↦ (dist_triangle q p (b i)).trans ?_, hb.step⟩
    have he : dist q p = dist x z := by
      dsimp only [q]
      rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
    dsimp only [t]
    rw [he, add_comm (criticalRadius n)]
    exact add_le_add_right (hb.active i) _
  have hseed : d 0 + (q - b 0) = x := by dsimp [q, z]; abel
  have hK : rayEvaluationClosure q b d ⊆ ball leftCenter s ∪ ball rightCenter s := by
    refine (closure_minimal ?_ (isClosed_closedBall.union isClosed_closedBall)).trans
      (union_subset_union (closedBall_subset_ball ht) (closedBall_subset_ball ht))
    refine range_subset_iff.mpr fun i ↦ ?_
    have hi : d i + (q - b i) ∈ closedBall (d i) t := by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hq.active i
    rcases hq.center i with hi' | hi'
    · exact Or.inl (hi' ▸ hi)
    · exact Or.inr ((mem_singleton_iff.mp hi') ▸ hi)
  have hO : rayEvaluationClosure q b d ⊆ closure (strictOrbit n s x) :=
    closure_mono (range_subset_iff.mpr fun i ↦ ⟨t, ht, hseed ▸ hq.eval_mem_orbit i⟩)
  refine ⟨hK (hseed ▸ subset_closure (mem_range_self 0)), fun hc ↦ ?_⟩
  have hsubK : rayEvaluationClosure q b d ⊆
      closure (strictOrbit n s x) ∩ (ball leftCenter s ∪ ball rightCenter s) :=
    fun y hy ↦ ⟨hO hy, hK hy⟩
  exact hr.not_countable_evaluationClosure hq (hc.mono hsubK)


/-- For a recurrent parallel slice ray with at least three heights in its normalized support,
the distinct split offsets supply pairwise disjoint infinite orbits that are dense in the
common evaluation closure. -/
theorem IsNormalizedWidthSupport.exists_disjoint_split_orbits_of_recurrent
    (hn : n ≠ 0) (h : IsSwitchRay n (criticalRadius n) p a c) (hr : IsRecurrentSwitchRay a c)
    {V : ℂ} (hV : ‖V‖ = 1) (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card) :
    let E := raySplitContacts n (criticalRadius n) p a c
    let K := rayEvaluationClosure p a c
    ∃ label : ℂ → ℂ,
      let O (z : ℂ) := orbit n n (criticalRadius n) (criticalRadius n) (label z + z)
      (∀ z ∈ E, (z, label z) ∈ closure (range fun i ↦ (p - a i, c i)) ∧
        HasStrictSplit n (criticalRadius n) (label z + z) ∧ (O z).Infinite ∧
        K ⊆ closure (K ∩ O z)) ∧ E.Pairwise (fun x y ↦ Disjoint (O x) (O y)) := by
  classical
  have hex (z : ℂ) (hz : z ∈ raySplitContacts n (criticalRadius n) p a c) :
      ∃ e, (z, e) ∈ closure (range fun i ↦ (p - a i, c i)) ∧
        e ∈ ({leftCenter, rightCenter} : Set ℂ) ∧ HasStrictSplit n (criticalRadius n) (e + z) := by
    obtain ⟨-, e, he, hsplit⟩ := hz
    exact ⟨e, closure_mono (image_subset_range _ _) (he 0),
      h.center_mem_of_mem_closure_tail (he 0), hsplit⟩
  choose! e he hcent hsplit using hex
  refine ⟨e, fun z hz ↦ ⟨he z hz, hsplit z hz, ?_⟩, ?_⟩
  · apply hr.infinite_orbit_dense_in_evaluationClosure hn h
    exact h.evaluationClosure_eq_image.symm ▸ ⟨(z, e z), he z hz, rfl⟩
  · intro z hz w hw hne
    exact hs.disjoint_orbits_split_of_three_le_card hn h hV hf htr j hY hcard
      hz hw hne (hcent z hz) (hcent w hw)

end TDCSG.CriticalRadius
