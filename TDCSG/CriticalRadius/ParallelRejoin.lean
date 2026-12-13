/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RejoinCount
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Rejoining paths on finitely many parallel lines

Small translations of blocks on finitely many parallel lines point along the lines.
Convexity makes blocks approachable from the same side comparable, so preferred rays
have at most two rejoining histories. At a boundary start, at most one side is possible.
-/

public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p V : ℂ} {S : Set ℂ} {order : LinearOrder ℂ}
  {a c b d e f : ℕ → ℂ}

private def ApproachesFrom (a c b d : ℕ → ℂ) (V : ℂ) (σ : Bool) (i m : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (q : ℕ) (t : ℝ), (if σ then 0 < t else t < 0) ∧ |t| < ε ∧
    ∀ l ≤ m, a (q + l) = b (i + l) + t • V ∧ c (q + l) = d (i + l)

private theorem IsSwitchRayLimit.exists_approach_side (hb : IsSwitchRayLimit a c b d)
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    (hV : ‖V‖ = 1) (hf : (range fun q ↦ ((a q - p) / V).im).Finite)
    (i m : ℕ) : ∃ σ : Bool, ApproachesFrom a c b d V σ i m := by
  have hV₀ : V ≠ 0 := by
    intro hz
    simp [hz] at hV
  obtain ⟨δ, hδ, hheight⟩ := exists_translation_radius_of_finite_heights p V hf
  obtain ⟨N, hN⟩ : ∃ N, ∀ q ≥ N, (a q, c q) ≠ (b i, d i) := by
    by_cases hvisit : ∃ j, (a j, c j) = (b i, d i)
    · obtain ⟨j, hj⟩ := hvisit
      exact ⟨j + 1, fun q hq he ↦ (show q ≠ j by omega) (h.injective (he.trans hj.symm))⟩
    · exact ⟨0, fun q _ he ↦ hvisit ⟨q, he⟩⟩
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ (q : ℕ) (t : ℝ), t ≠ 0 ∧ |t| < ε ∧
        ∀ l ≤ m, a (q + l) = b (i + l) + t • V ∧ c (q + l) = d (i + l) := by
    obtain ⟨q, hq, v, hv, hblock⟩ := hb.exists_block hn h i m N (lt_min hε hδ)
    have h₀ := hblock 0 (Nat.zero_le m)
    simp only [Nat.add_zero] at h₀
    have him := hheight (hv.trans_le (min_le_right _ _))
      (hb.heights_subset hf (mem_range_self i))
      (show ((b i + v - p) / V).im ∈ range (fun q ↦ ((a q - p) / V).im) by
        rw [← h₀.1]
        exact mem_range_self q)
    let t := (v / V).re
    have hcast : (t : ℂ) = v / V := Complex.ext rfl (by simpa only [ofReal_im] using him.symm)
    have hvec : t • V = v := by
      rw [Complex.real_smul, hcast, div_mul_cancel₀ _ hV₀]
    refine ⟨q, t, fun ht ↦ hN q hq ?_, ?_, ?_⟩
    · exact Prod.ext (by simpa only [← hvec, ht, zero_smul, add_zero] using h₀.1) h₀.2
    · simpa only [← hvec, norm_smul, Real.norm_eq_abs, hV, mul_one] using
        hv.trans_le (min_le_left _ _)
    · simpa only [hvec] using hblock
  by_cases hpos : ApproachesFrom a c b d V true i m
  · exact ⟨true, hpos⟩
  change ¬ ∀ ε > (0 : ℝ), ∃ (q : ℕ) (t : ℝ), 0 < t ∧ |t| < ε ∧
    ∀ l ≤ m, a (q + l) = b (i + l) + t • V ∧ c (q + l) = d (i + l) at hpos
  obtain ⟨δ, hδ⟩ := not_forall.mp hpos
  obtain ⟨hδ₀, hδ'⟩ := not_imp.mp hδ
  refine ⟨false, fun ε hε ↦ ?_⟩
  obtain ⟨q, t, htn, ht, hblock⟩ := hnear (min ε δ) (lt_min hε hδ₀)
  have htnpos : ¬ 0 < t := fun hp ↦ hδ' ⟨q, t, hp, ht.trans_le (min_le_right _ _), hblock⟩
  exact ⟨q, t, lt_of_le_of_ne (not_lt.mp htnpos) htn, ht.trans_le (min_le_left _ _), hblock⟩

private theorem active_of_smaller_parallel_translation {z : ℂ} {t u : ℝ} {σ : Bool}
    (ht : if σ then 0 < t else t < 0) (hu : if σ then 0 < u else u < 0) (hsmall : |t| < |u|)
    (hz : dist p z ≤ r) (hzu : dist p (z + u • V) ≤ r) :
    dist p (z + t • V) ≤ r := by
  have hu₀ : u ≠ 0 := by
    cases σ
    · exact ne_of_lt hu
    · exact ne_of_gt hu
  have hratio : 0 < t / u := by
    cases σ
    · exact div_pos_of_neg_of_neg ht hu
    · exact div_pos ht hu
  have hratio' : t / u < 1 := by
    calc
      t / u ≤ |t / u| := le_abs_self _
      _ < 1 := by rw [abs_div, div_lt_one (abs_pos.mpr hu₀)]; exact hsmall
  have hmem := (convex_closedBall p r).add_smul_sub_mem (mem_closedBall_comm.mpr hz)
    (mem_closedBall_comm.mpr hzu) ⟨hratio.le, hratio'.le⟩
  rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hu₀] at hmem
  exact mem_closedBall_comm.mp hmem

private theorem IsPreferredSwitchRay.exists_parallel_competitor
    (h : IsPreferredSwitchRay n r p S order a c)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) (heRay : IsSwitchRay n r p e f) (hV : ‖V‖ = 1)
    {σ : Bool} {i j m k : ℕ} (hi : ApproachesFrom a c b d V σ i m)
    (hj : ApproachesFrom a c e f V σ j k) :
    ∃ q : ℕ, ∃ v : ℂ,
      (∀ l ≤ m, a (q + l) = b (i + l) + v ∧ c (q + l) = d (i + l)) ∧
      ∀ l ≤ k, e (j + l) + 0 + v ∈ S ∧ dist p (e (j + l) + 0 + v) ≤ r := by
  obtain ⟨ε, hε, hmoves⟩ := hS.exists_translation_radius
  obtain ⟨q', u, hu, -, hj'⟩ := hj 1 one_pos
  have hupos : 0 < |u| := by
    apply abs_pos.mpr
    cases σ
    · exact ne_of_lt hu
    · exact ne_of_gt hu
  obtain ⟨q, t, ht, ht', hi'⟩ := hi (min ε |u|) (lt_min hε hupos)
  have hnorm : ‖t • V‖ < ε := by
    simpa only [norm_smul, Real.norm_eq_abs, hV, mul_one] using ht'.trans_le (min_le_left _ _)
  have hallow : ∀ x ∈ S, x + t • V ∈ S :=
    hmoves _ hnorm ⟨b i, hb.mem_allowed hS.isClosed h.mem_allowed _, by
      have h₀ : a q = b i + t • V := by
        simpa only [Nat.add_zero] using (hi' 0 (Nat.zero_le _)).1
      exact h₀ ▸ h.mem_allowed q⟩
  refine ⟨q, t • V, hi', fun l hl ↦ ?_⟩
  rw [add_zero]
  refine ⟨hallow _ (he.mem_allowed hS.isClosed h.mem_allowed _), ?_⟩
  exact active_of_smaller_parallel_translation ht hu (ht'.trans_le (min_le_right _ _))
    (heRay.active _) (by rw [← (hj' l hl).1]; exact h.active (q' + l))

private theorem IsPreferredSwitchRay.eq_of_rejoin_of_same_approach
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) (hV : ‖V‖ = 1) {σ : Bool} {i j m k : ℕ}
    (hi : ApproachesFrom a c b d V σ i m) (hj : ApproachesFrom a c e f V σ j k)
    (hstart : (b i, d i) = (e j, f j)) (hend : (b (i + m), d (i + m)) = (e (j + k), f (j + k))) :
    m = k ∧ ∀ l ≤ m, (b (i + l), d (i + l)) = (e (j + l), f (j + l)) := by
  have hbRay := hb.isSwitchRay hn h.toIsSwitchRay
  have heRay := he.isSwitchRay hn h.toIsSwitchRay
  have hstart' : (b i, d i) = (e j + 0, f j) := by simpa only [add_zero] using hstart
  have hend' : (b (i + m), d (i + m)) = (e (j + k) + 0, f (j + k)) := by
    simpa only [add_zero] using hend
  simpa only [add_zero] using h.eq_of_aligned_competitors hbRay heRay hstart' hend'
    (h.exists_parallel_competitor hS hb he heRay hV hi hj)
    (by simpa only [neg_zero] using h.exists_parallel_competitor hS he hb hbRay hV hj hi)

private def HistoryApproachesFrom (a c : ℕ → ℂ) (V : ℂ) (u v : ℂ × ℂ)
    (w : List (ℂ × ℂ)) (σ : Bool) : Prop :=
  ∃ (b d : ℕ → ℂ) (i m : ℕ), IsSwitchRayLimit a c b d ∧ (b i, d i) = u ∧
    (b (i + m), d (i + m)) = v ∧
    w = List.ofFn (fun l : Fin (m + 1) ↦ (b (i + l), d (i + l))) ∧
    ApproachesFrom a c b d V σ i m

private theorem IsSwitchRay.exists_history_approach_side (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    (hV : ‖V‖ = 1) (hf : (range fun q ↦ ((a q - p) / V).im).Finite)
    {u v : ℂ × ℂ} {w : List (ℂ × ℂ)} (hw : w ∈ rejoinHistories a c u v) :
    ∃ σ, HistoryApproachesFrom a c V u v w σ := by
  obtain ⟨b, d, i, m, hb, hstart, hend, rfl⟩ := hw
  obtain ⟨σ, hσ⟩ := hb.exists_approach_side h hn hV hf i m
  exact ⟨σ, b, d, i, m, hb, hstart, hend, rfl, hσ⟩

private theorem IsPreferredSwitchRay.eq_of_histories_same_approach
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hV : ‖V‖ = 1)
    {u v : ℂ × ℂ} {x y : List (ℂ × ℂ)} {σ : Bool}
    (hx : HistoryApproachesFrom a c V u v x σ) (hy : HistoryApproachesFrom a c V u v y σ) :
    x = y := by
  obtain ⟨b, d, i, m, hb, hstart₁, hend₁, rfl, hi⟩ := hx
  obtain ⟨e, f, j, k, he, hstart₂, hend₂, rfl, hj⟩ := hy
  obtain ⟨rfl, heq⟩ := h.eq_of_rejoin_of_same_approach hn hS hb he hV hi hj
    (hstart₁.trans hstart₂.symm) (hend₁.trans hend₂.symm)
  exact List.ofFn_inj.mpr (funext fun l ↦ heq l (Nat.le_of_lt_succ l.isLt))

/-- A preferred ray on finitely many parallel lines has at most two limiting histories
between fixed labelled states, at every radius. -/
theorem IsPreferredSwitchRay.encard_rejoinHistories_le_two_of_finite_heights
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hV : ‖V‖ = 1)
    (hf : (range fun q ↦ ((a q - p) / V).im).Finite) (u v : ℂ × ℂ) :
    (rejoinHistories a c u v).encard ≤ 2 := by
  choose! side hside using fun x hx ↦
    h.toIsSwitchRay.exists_history_approach_side hn hV hf (w := x) (u := u) (v := v) hx
  have hinj : InjOn side (rejoinHistories a c u v) := by
    intro x hx y hy heq
    have hys := hside y hy
    rw [← heq] at hys
    exact h.eq_of_histories_same_approach hn hS hV (hside x hx) hys
  calc
    _ ≤ (univ : Set Bool).encard := encard_le_encard_of_injOn (mapsTo_univ _ _) hinj
    _ = 2 := by
      simp only [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]

private theorem dist_lt_of_opposite_active_translations {z : ℂ} {t u : ℝ}
    (hV : V ≠ 0) (ht : t < 0) (hu : 0 < u)
    (hzt : dist p (z + t • V) ≤ r) (hzu : dist p (z + u • V) ≤ r) :
    dist p z < r := by
  have hgap : 0 < u - t := sub_pos.mpr (ht.trans hu)
  have hθ : -t / (u - t) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (neg_pos.mpr ht) hgap, (div_lt_one hgap).mpr (by linarith only [hu])⟩
  have hdiff : (z + u • V) - (z + t • V) = (u - t) • V := by rw [sub_smul]; abel
  have hseg : z ∈ openSegment ℝ (z + t • V) (z + u • V) := by
    rw [openSegment_eq_image']
    refine ⟨_, hθ, ?_⟩
    change z + t • V + (-t / (u - t)) • ((z + u • V) - (z + t • V)) = z
    rw [hdiff, smul_smul, div_mul_cancel₀ _ hgap.ne', neg_smul]
    abel
  have hne : z + t • V ≠ z + u • V := by
    intro he
    rw [he, sub_self] at hdiff
    exact smul_ne_zero hgap.ne' hV hdiff.symm
  have hstrict := (strictConvex_closedBall ℝ p r).openSegment_subset
    (mem_closedBall_comm.mpr hzt) (mem_closedBall_comm.mpr hzu) hne hseg
  rw [interior_closedBall' p r] at hstrict
  exact mem_ball_comm.mp hstrict

private theorem IsSwitchRay.eq_approach_side_of_boundary
    (h : IsSwitchRay n r p a c) (hV : ‖V‖ = 1)
    {u v : ℂ × ℂ} {x y : List (ℂ × ℂ)} {σ τ : Bool}
    (hu : dist p u.1 = r) (hx : HistoryApproachesFrom a c V u v x σ)
    (hy : HistoryApproachesFrom a c V u v y τ) : σ = τ := by
  obtain ⟨b, d, i, m, -, hstart₁, -, -, hi⟩ := hx
  obtain ⟨e, f, j, k, -, hstart₂, -, -, hj⟩ := hy
  obtain ⟨q, t, ht, -, hq⟩ := hi 1 one_pos
  obtain ⟨q', s, hs, -, hq'⟩ := hj 1 one_pos
  have htact : dist p (u.1 + t • V) ≤ r := by
    have h₀ : a q = u.1 + t • V := by
      simpa only [Nat.add_zero, show b i = u.1 from congrArg Prod.fst hstart₁] using
        (hq 0 (Nat.zero_le m)).1
    rw [← h₀]
    exact h.active q
  have hsact : dist p (u.1 + s • V) ≤ r := by
    have h₀ : a q' = u.1 + s • V := by
      simpa only [Nat.add_zero, show e j = u.1 from congrArg Prod.fst hstart₂] using
        (hq' 0 (Nat.zero_le k)).1
    rw [← h₀]
    exact h.active q'
  have hV₀ : V ≠ 0 := by
    intro he
    simp [he] at hV
  cases σ <;> cases τ
  · rfl
  · exact ((dist_lt_of_opposite_active_translations hV₀ ht hs htact hsact).ne hu).elim
  · exact ((dist_lt_of_opposite_active_translations hV₀ hs ht hsact htact).ne hu).elim
  · rfl

/-- From a boundary starting state on finitely many parallel lines, a preferred ray
admits at most one limiting history to any labelled endpoint. -/
theorem IsPreferredSwitchRay.subsingleton_rejoinHistories_of_finite_heights_of_boundary
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hV : ‖V‖ = 1)
    (hf : (range fun q ↦ ((a q - p) / V).im).Finite) {u : ℂ × ℂ}
    (hu : dist p u.1 = r) (v : ℂ × ℂ) : (rejoinHistories a c u v).Subsingleton := by
  intro x hx y hy
  obtain ⟨σ, hσ⟩ := h.toIsSwitchRay.exists_history_approach_side hn hV hf hx
  obtain ⟨τ, hτ⟩ := h.toIsSwitchRay.exists_history_approach_side hn hV hf hy
  rw [← h.toIsSwitchRay.eq_approach_side_of_boundary hV hu hσ hτ] at hτ
  exact h.eq_of_histories_same_approach hn hS hV hσ hτ

end TDCSG.CriticalRadius
