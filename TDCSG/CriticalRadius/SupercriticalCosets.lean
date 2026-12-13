/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchWalk
public import TDCSG.CriticalRadius.FrameTileConverse

/-!
# Finite coset covers above the critical radius

Small frame tiles at the critical radius yield infinite switch walks at any larger radius.
Each tile uses finitely many pulled-back centres up to shifts in a subgroup with a proper
integer height.
-/

@[expose] public section

open Complex Metric Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)
open SwitchWalk (CosetVertex cosetAdj)

private instance {n : ℕ} {p : ℂ} {r : ℝ} {A : Finset ℂ} {H : AddSubgroup ℂ} :
    Std.Symm (cosetAdj n p r A H) where
  symm v w := by
    rintro ⟨hv, hw, k, hk⟩
    refine ⟨hw, hv, k, ?_⟩
    rw [← neg_sub w.1 v.1, mul_neg, hk, neg_sub]

private theorem cosetSwitchVertex_sub {p a c x : ℂ} {s r : ℝ} {A : Finset ℂ}
    {H : AddSubgroup ℂ} (hA : a ∈ A) (ha : dist p a ≤ s) (hc : c ∈ DiskCenter)
    (hx : x ∈ H) (hxnorm : ‖x‖ ≤ r - s) : CosetVertex p r A H (a - x, c) := by
  refine ⟨?_, hc, a, hA, ?_⟩
  · have hdist : dist a (a - x) = ‖x‖ := by rw [dist_eq_norm, sub_sub_cancel]
    calc
      dist p (a - x) ≤ dist p a + dist a (a - x) := dist_triangle _ _ _
      _ ≤ s + (r - s) := add_le_add ha (hdist ▸ hxnorm)
      _ = r := by ring
  · simpa only [sub_sub_cancel_left, neg_mem_iff] using hx

-- Every reachable frame can be written relative to its last active physical centre.
-- Translating its pulled-back centres by an offset in the subgroup preserves the path.
private theorem exists_coset_switch_path_of_reachableFrame {n : ℕ} {p : ℂ} {s r : ℝ}
    {c₀ : DiskCenter} (hc₀ : dist p (c₀ : ℂ) ≤ s) {H : AddSubgroup ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n s p f) :
    ∃ (a c : ℂ) (k : ℕ) (A : Finset ℂ), a ∈ A ∧ c ∈ DiskCenter ∧ dist p a ≤ s ∧
      Letter.factor n .a ^ k = f.1 ∧ c - f.1 * a = f.2 ∧
      ∀ ⦃B : Finset ℂ⦄, A ⊆ B → ∀ ⦃x : ℂ⦄, x ∈ H → ‖x‖ ≤ r - s →
        ReflTransGen (cosetAdj n p r B H) (↑c₀ - x, ↑c₀) (a - x, c) := by
  classical
  let q := Letter.factor n .a
  induction hf with
  | one =>
    exact ⟨c₀, c₀, 0, {↑c₀}, Finset.mem_singleton_self _, c₀.2, hc₀, pow_zero q,
      by simp, fun _ _ _ _ _ ↦ .refl⟩
  | @step u b c' _ hc' hmem ih =>
    obtain ⟨a, c, k, A, hA, hc, ha, hk, hb, hpath⟩ := ih
    change q ^ k = u at hk
    change c - u * a = b at hb
    have hunorm : ‖u‖ = 1 := by rw [← hk, norm_pow, Letter.norm_factor, one_pow]
    have hu : u ≠ 0 := norm_ne_zero_iff.1 (hunorm ▸ one_ne_zero)
    let a' := (c' - b) / u
    have ha'e : u * a' = c' - b := by rw [mul_comm, div_mul_cancel₀ _ hu]
    have ha' : dist p a' ≤ s := by
      have he : u * (p - a') = u * p + b - c' := by rw [mul_sub, ha'e]; abel
      have hdist := mem_closedBall.1 hmem
      rwa [dist_eq_norm, ← he, norm_mul, hunorm, one_mul, ← dist_eq_norm] at hdist
    refine ⟨a', c', k + 1, insert a' A, Finset.mem_insert_self _ _, hc', ha', ?_, ?_, ?_⟩
    · change q ^ (k + 1) = q * u
      rw [pow_succ', hk]
    · change c' - (q * u) * a' = c' + q * (b - c')
      rw [mul_assoc, ha'e]
      ring
    · intro B hB x hx hxnorm
      have hAB : A ⊆ B := (Finset.subset_insert _ _).trans hB
      refine (hpath hAB hx hxnorm).tail
        ⟨cosetSwitchVertex_sub (hAB hA) ha hc hx hxnorm,
          cosetSwitchVertex_sub (hB (Finset.mem_insert_self _ _)) ha' hc' hx hxnorm, k, ?_⟩
      change q ^ k * ((a' - x) - (a - x)) = c' - c
      rw [hk, show (a' - x) - (a - x) = a' - a by abel, mul_sub, ha'e, ← hb]
      abel

-- Two frames witnessing a shift provide paths that can be joined at their final centres.
private theorem exists_coset_switch_path_of_frameShift {n : ℕ} {p δ : ℂ} {s r : ℝ}
    {c₀ : DiskCenter} (hc₀ : dist p (c₀ : ℂ) ≤ s) {H : AddSubgroup ℂ}
    (hδ : FrameShift n s p δ) (hδH : δ ∈ H) :
    ∃ A : Finset ℂ, ∀ ⦃B : Finset ℂ⦄, A ⊆ B → ∀ ⦃x : ℂ⦄, x ∈ H →
      ‖x‖ ≤ r - s → ‖x + δ‖ ≤ r - s →
      ReflTransGen (cosetAdj n p r B H) (↑c₀ - x, ↑c₀) (↑c₀ - (x + δ), ↑c₀) := by
  classical
  obtain ⟨u, b, h₁, h₂⟩ := hδ
  obtain ⟨a₁, c₁, k₁, A₁, hA₁, hc₁, ha₁, hk₁, hb₁, hp₁⟩ :=
    exists_coset_switch_path_of_reachableFrame (r := r) (H := H) hc₀ h₁
  obtain ⟨a₂, c₂, _, A₂, hA₂, hc₂, ha₂, _, hb₂, hp₂⟩ :=
    exists_coset_switch_path_of_reachableFrame (r := r) (H := H) hc₀ h₂
  refine ⟨A₁ ∪ A₂, fun B hB x hx hxnorm hxδnorm ↦ ?_⟩
  have hB₁ : A₁ ⊆ B := Finset.subset_union_left.trans hB
  have hB₂ : A₂ ⊆ B := Finset.subset_union_right.trans hB
  have hxδ := H.add_mem hx hδH
  -- Follow the second frame at offset `x`, switch, and reverse the first at offset `x + δ`.
  refine ((hp₂ hB₂ hx hxnorm).tail ?_).trans (symm (hp₁ hB₁ hxδ hxδnorm))
  refine ⟨cosetSwitchVertex_sub (hB₂ hA₂) ha₂ hc₂ hx hxnorm,
    cosetSwitchVertex_sub (hB₁ hA₁) ha₁ hc₁ hxδ hxδnorm, k₁, ?_⟩
  change Letter.factor n .a ^ k₁ * ((a₁ - (x + δ)) - (a₂ - x)) = c₁ - c₂
  rw [hk₁]
  linear_combination hb₂ - hb₁

/-- A frame tile in a fixed subgroup yields a normalized injective ray in finitely many
cosets once the radius margin accommodates the tile. The initial centre can be any centre
active at the enlarged radius. -/
theorem FrameTile.exists_infinite_switch_walk_with_finite_coset_cover
    {n : ℕ} {p v w d : ℂ} {s r : ℝ} {H : AddSubgroup ℂ} {c₀ c₁ : DiskCenter}
    (ht : FrameTile n s p v w d) (hn : n ≠ 0) (hr : 2 * (‖v‖ + ‖w‖) ≤ r - s)
    (hvH : v ∈ H) (hwH : w ∈ H) (hdH : d ∈ H)
    (hc₀ : dist p (c₀ : ℂ) ≤ s) (hc₁ : dist p (c₁ : ℂ) ≤ r) :
    ∃ (a c : ℕ → ℂ) (A : Finset ℂ),
      a 0 = c₁ ∧ c 0 = c₁ ∧ Function.Injective (fun i ↦ (a i, c i)) ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ∀ i, ∃ b ∈ A, a i - b ∈ H := by
  classical
  obtain ⟨Av, hpathv⟩ := exists_coset_switch_path_of_frameShift (r := r) hc₀ ht.shift_v.neg
    (H.neg_mem hvH)
  obtain ⟨Aw, hpathw⟩ := exists_coset_switch_path_of_frameShift (r := r) hc₀ ht.shift_w.neg
    (H.neg_mem hwH)
  obtain ⟨Ad, hpathd⟩ := exists_coset_switch_path_of_frameShift (r := r) hc₀ ht.shift_d hdH
  let A : Finset ℂ := {↑c₀, ↑c₁} ∪ (Av ∪ Aw ∪ Ad)
  have hA : Av ∪ Aw ∪ Ad ⊆ A := Finset.subset_union_right
  let S := cosetAdj n p r A H
  let start (x : ℂ) : ℂ × ℂ := (↑c₀ - x, ↑c₀)
  let P : Set ℂ := {x | x ∈ H ∧ ReflTransGen S (start 0) (start x)}
  have hP : P.Infinite := by
    refine ht.infinite_of_closed_under_shifts (R := r - s) (P := P)
      hr ⟨H.zero_mem, .refl⟩ ?_ ?_ ?_
    · intro x hx hxv hmem
      refine ⟨H.sub_mem hmem.1 hvH, hmem.2.trans ?_⟩
      simpa only [← sub_eq_add_neg] using
        hpathv (B := A) (Finset.subset_union_left.trans (Finset.subset_union_left.trans hA))
          hmem.1 hx (sub_eq_add_neg x v ▸ hxv)
    · intro x hx hxw hmem
      refine ⟨H.sub_mem hmem.1 hwH, hmem.2.trans ?_⟩
      simpa only [← sub_eq_add_neg] using
        hpathw (B := A) (Finset.subset_union_right.trans (Finset.subset_union_left.trans hA))
          hmem.1 hx (sub_eq_add_neg x w ▸ hxw)
    · intro x hx hxd hmem
      exact ⟨H.add_mem hmem.1 hdH, hmem.2.trans
        (hpathd (Finset.subset_union_right.trans hA) hmem.1 hx hxd)⟩
  have hstart : Function.Injective start := by
    intro x y hxy
    exact sub_right_inj.1 (congrArg Prod.fst hxy)
  -- Both initial centres evaluate to the same seed, so one switch joins them.
  have hedge : S (↑c₁, ↑c₁) (start 0) := by
    have hc₀' : dist p (c₀ : ℂ) ≤ r := by linarith only [hc₀, hr, norm_nonneg v, norm_nonneg w]
    simp only [S, start, cosetAdj, CosetVertex, sub_zero]
    exact ⟨⟨hc₁, c₁.2, ↑c₁, by simp [A], by simp⟩,
      ⟨hc₀', c₀.2, ↑c₀, by simp [A], by simp⟩, 0, by simp⟩
  have hreach : {z | ReflTransGen S (↑c₁, ↑c₁) z}.Infinite :=
    (hP.image hstart.injOn).mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.head hedge)
  have hfinite (x : ℂ × ℂ) : {y | S x y}.Finite := by
    refine (SwitchWalk.finite_targets hn x).subset ?_
    rintro y ⟨_, ⟨_, hc, _⟩, hk⟩
    exact ⟨hc, hk⟩
  obtain ⟨z, hz₀, hzinj, hz⟩ := SwitchWalk.exists_injective_walk hfinite hreach
  let a (i : ℕ) := (z i).1
  let c (i : ℕ) := (z i).2
  have hcenter (i : ℕ) : c i ∈ DiskCenter := (hz i).1.2.1
  refine ⟨a, c, A, congrArg Prod.fst hz₀, congrArg Prod.snd hz₀, hzinj, ?_, hcenter,
    fun i ↦ (hz i).1.1, fun i ↦ (hz i).2.2, ?_, fun i ↦ (hz i).1.2.2⟩
  · intro ha
    apply infinite_range_of_injective hzinj
    refine (ha.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hcenter i⟩
  · intro i hc
    obtain ⟨k, hk⟩ := (hz i).2.2
    change Letter.factor n .a ^ k * (a (i + 1) - a i) = c (i + 1) - c i at hk
    rw [hc, sub_self] at hk
    have hq : Letter.factor n .a ^ k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have ha : a (i + 1) = a i := sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left hq)
    exact Nat.succ_ne_self i (hzinj (Prod.ext ha hc))

/-- Every radius strictly above the attained critical radius admits an infinite normalized
switch walk covered by finitely many cosets of a subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_with_finite_coset_cover_of_criticalRadius_lt
    {n : ℕ} {r : ℝ} (hn : (infiniteRadii n).Nonempty) (hr : criticalRadius n < r) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      a 0 = c 0 ∧ Function.Injective (fun i ↦ (a i, c i)) ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ∀ i, ∃ b ∈ A, a i - b ∈ H := by
  classical
  let s := criticalRadius n
  have hn₀ := order_ne_zero_of_nonempty hn
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hn
  obtain ⟨c₀, hc₀⟩ := SwitchWalk.exists_active_center_of_infinite_orbit hp
  obtain ⟨v, w, d, ht, hv, hw, H, h, hproper, hvH, hwH, hdH⟩ :=
    exists_frameTile_with_proper_height_of_infinite_orbit hn₀ hp
      (show 0 < (r - s) / 4 by linarith only [hr])
  obtain ⟨a, c, A, ha, hc, hwalk⟩ :=
    ht.exists_infinite_switch_walk_with_finite_coset_cover hn₀
      (r := r) (by linarith only [hv, hw]) hvH hwH hdH hc₀ (hc₀.trans hr.le)
  exact ⟨p, a, c, A, H, h, hproper, ha.trans hc.symm, hwalk⟩

end TDCSG.CriticalRadius
