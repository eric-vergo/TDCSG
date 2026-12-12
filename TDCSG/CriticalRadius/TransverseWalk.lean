/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetWalk
import TDCSG.CriticalRadius.TransverseContacts

/-!
# Three critical contacts from a switch walk with bounded auxiliary coordinates

Suppose an infinite-range normalized switch walk at the critical radius has a finite
coset cover with bounded auxiliary offsets. If the covering subgroup has dense image in the
product of the complex plane and the auxiliary space and its integer height is proper
jointly with the product coordinates, a circle of the critical radius passes through
three distinct points of twice the integral rotation ring. The auxiliary space may
have dimension zero.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

local notation "O[" n "]" => Algebra.adjoin ℤ ({Letter.factor n Letter.a} : Set ℂ)

private theorem countable_of_joint_proper {H : AddSubgroup ℂ} (h : H →+ ℤ) {k : ℕ}
    (w : H →+ (Fin k → ℝ))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite) :
    Countable H := by
  let S (m : ℕ) : Set H := {z | |h z| ≤ (m : ℤ) ∧ ‖(z : ℂ)‖ ≤ (m : ℝ) ∧ ‖w z‖ ≤ (m : ℝ)}
  have hS : (⋃ m, S m).Countable := countable_iUnion fun m ↦ (hproper m m).countable
  refine countable_univ_iff.1 (hS.mono ?_)
  intro z _
  obtain ⟨m, hm⟩ := exists_nat_ge (max (↑|h z| : ℝ) (max ‖(z : ℂ)‖ ‖w z‖))
  obtain ⟨hh, hnorm⟩ := max_le_iff.1 hm
  obtain ⟨hz, hw⟩ := max_le_iff.1 hnorm
  refine mem_iUnion.2 ⟨m, ?_⟩
  exact ⟨by exact_mod_cast hh, hz, hw⟩

open CosetWalk in
/-- An infinite normalized switch walk at the critical radius with a finite coset cover,
bounded auxiliary offsets, joint density and joint properness forces a circle through
three distinct points of twice the integral rotation ring. -/
theorem exists_three_contacts_criticalRadius_of_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ) (hdense : DenseRange (fun z : H ↦ ((z : ℂ), w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ p a b : ℂ, a ∈ O[n] ∧ b ∈ O[n] ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n ∧
      ‖p - 2 * b‖ = criticalRadius n := by
  classical
  have hr : 0 < criticalRadius n := by
    refine lt_of_not_ge fun hr ↦ hinf ((finite_singleton p).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_singleton_iff.2 (dist_le_zero.1 ((hactive i).trans hr)).symm
  let _ : Countable H := countable_of_joint_proper h w hproper
  obtain ⟨t, ht, htB, hsep⟩ := exists_pos_smul_lt_avoiding_coordinate_contacts w hr B
  let wt : H →+ (Fin k → ℝ) := (AddMonoidHom.smul t).comp w
  let g := H.subtype.prod wt
  let e (b : ℂ) : ℂ × (Fin k → ℝ) := (b, 0)
  let F := (Homeomorph.refl ℂ).prodCongr (Homeomorph.smulOfNeZero (α := Fin k → ℝ) t ht.ne')
  have hdense' : DenseRange g := F.surjective.denseRange.comp hdense F.continuous
  have hproper' (L : ℤ) (R : ℝ) : {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite := by
    refine (hproper L (max R (R / t))).subset ?_
    rintro z ⟨hz, hRz⟩
    change max ‖(z : ℂ)‖ ‖t • w z‖ ≤ R at hRz
    obtain ⟨hc, hw⟩ := max_le_iff.1 hRz
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm] at hw
    exact ⟨hz, hc.trans (le_max_left ..), ((le_div_iff₀ ht).2 hw).trans (le_max_right ..)⟩
  choose b hb z hz hzb using hcoset
  let v (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a i := (hz i).symm
  have hvinf : (range v).Infinite := by
    intro hfin
    refine hinf ((hfin.image center).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, mem_range_self i, hv i⟩
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by
    simpa only [Adj, hv] using hstep i
  have hactive' (i : ℕ) : dist (p, 0) (e (v i).1 + g (v i).2.1) ≤ criticalRadius n := by
    change max (dist p (center (v i))) (dist 0 (0 + t • w (z i))) ≤ criticalRadius n
    rw [hv, zero_add, dist_zero_left, norm_smul, Real.norm_of_nonneg ht.le, max_le_iff]
    exact ⟨hactive i, ((mul_le_mul_of_nonneg_left (hzb i) ht.le).trans_lt htB).le⟩
  let h' := if BddAbove (range fun i ↦ h (z i)) then -h else h
  have hproper'' (L : ℤ) (R : ℝ) : {z : H | |h' z| ≤ L ∧ ‖g z‖ ≤ R}.Finite := by
    by_cases hh : BddAbove (range fun i ↦ h (z i)) <;> simpa [h', hh] using hproper' L R
  let G := stripGraphOf hn A h' e g hproper''
  have hunbounded : ¬ BddAbove (range fun i ↦ G.height (v i)) := by
    change ¬ BddAbove (range fun i ↦ h' (z i))
    by_cases hh : BddAbove (range fun i ↦ h (z i))
    · let G₀ := stripGraphOf hn A h e g hproper'
      have hlow := not_bddAbove_neg_height_of_active_walk G₀ v hvinf hactive' hh
      change ¬ BddAbove (range fun i ↦ -h (z i)) at hlow
      simpa only [h', ite_eq_left hh, AddMonoidHom.neg_apply] using hlow
    · simp [h', hh]
  have havoid : ¬ G.CanAvoidContacts (criticalRadius n) :=
    G.not_canAvoidContacts_criticalRadius (hasTranslationsOf hn A h' e g hdense' hproper'') n
      (fun x ↦ eval x.1) (fun x ↦ finite_eval_fiber A H x.1)
      (fun x s _ _ hu hv huv ↦ eval_mem_orbit x.1 s
        ((le_max_left ..).trans hu) ((le_max_left ..).trans hv) huv)
      ⟨(p, 0), v 0, G.reachesUnbounded_of_walk v hactive' hstep' hunbounded⟩
  obtain ⟨_, _, _, _, _, hua, hub, huc, hab, hac, hbc, ha, hb, hc⟩ :=
    G.exists_three_reachable_physical_contacts hr
      (fun u v j ↦ by
        change (0 + t • w u.2.1) j - (0 + t • w v.2.1) j ≠ 2 * criticalRadius n
        simpa only [zero_add] using hsep u.2.1 v.2.1 j) havoid
  exact exists_three_contacts_of_paths hn rfl hua hub huc hab hac hbc ha hb hc

open CosetWalk in
/-- An infinite normalized switch walk with a finite coset cover and bounded auxiliary
offsets forces the critical radius to be algebraic under joint density and properness. -/
theorem isAlgebraic_criticalRadius_of_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ) (hdense : DenseRange (fun z : H ↦ ((z : ℂ), w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
    exists_three_contacts_criticalRadius_of_transverse_walk hn A H h w B hdense hproper
      hinf hcoset hcenter hactive hstep
  exact isAlgebraic_radius_of_rotation_contacts hb hd hb₀ hd₀ hbd hq hqb hqd

end TDCSG.CriticalRadius
