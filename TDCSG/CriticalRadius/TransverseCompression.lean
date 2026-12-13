/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.CriticalRadius.CommonSourceShifts
import TDCSG.CriticalRadius.FrameTile

/-!
# Compressing bounded transverse switch walks

An infinite switch walk with a bounded transverse cover yields an infinite switch walk
at the same radius with a finite coset cover by a subgroup with proper planar height.
-/

@[expose] public section

open Complex Metric Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter Vertex center)
open SwitchWalk (CosetVertex cosetAdj)

private theorem reflTransGen_cosetAdj_of_path {n : ℕ} {A A' : Finset ℂ}
    {H H' : AddSubgroup ℂ} {E : Type} [NormedAddCommGroup E]
    {G : StripGraph (Vertex A H) E} (hAdj : G.Adj = CosetWalk.Adj n)
    {C : Set (Vertex A H)} (hC : ∀ u ∈ C, center u ∈ A')
    {x z : ℂ} {r : ℝ} (hz : z ∈ H') {u v : Vertex A H}
    (hp : G.Path (fun i ↦ i ∈ C ∧ dist (x - z) (center i) ≤ r) u v) :
    ReflTransGen (cosetAdj n x r A' H') (z + center u, u.2.2) (z + center v, v.2.2) := by
  have hvertex (i : Vertex A H) (hi : i ∈ C ∧ dist (x - z) (center i) ≤ r) :
      CosetVertex x r A' H' (z + center i, i.2.2) := by
    refine ⟨?_, i.2.2.property, center i, hC i hi.1, ?_⟩
    · simpa only [dist_eq_norm, sub_add_eq_sub_sub] using hi.2
    · simpa only [add_sub_cancel_right] using hz
  induction hp with
  | nil => exact .refl
  | @cons u v _ hu huv hp ih =>
    rw [hAdj] at huv
    obtain ⟨m, hm⟩ := huv
    refine ReflTransGen.head ⟨hvertex _ hu, hvertex _ hp.source, m, ?_⟩ ih
    change exp (-(2 * π * I / n)) ^ m * ((z + center v) - (z + center u)) = _
    simpa only [add_sub_add_left_eq_sub] using hm

/-- An infinite switch walk with a bounded transverse cover admits an injective switch walk
at the same radius with a finite coset cover by a subgroup with a proper integer height
in the plane. The phase and the walk may change. -/
theorem exists_injective_switch_walk_with_finite_coset_cover_of_bounded_transverse_walk
    {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    {k : ℕ} (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ DiskCenter) (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ (p' : ℂ) (a' c' : ℕ → ℂ) (A' : Finset ℂ) (H' : AddSubgroup ℂ) (h' : H' →+ ℤ),
      (∀ (L : ℤ) (R : ℝ), {z : H' | |h' z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      Function.Injective (fun i ↦ (a' i, c' i)) ∧ (range a').Infinite ∧
      (∀ i, c' i ∈ DiskCenter) ∧ (∀ i, dist p' (a' i) ≤ r) ∧
      (∀ i, ∃ m : ℕ,
        exp (-(2 * π * I / n)) ^ m * (a' (i + 1) - a' i) = c' (i + 1) - c' i) ∧
      (∀ i, c' (i + 1) ≠ c' i) ∧ ∀ i, ∃ b ∈ A', a' i - b ∈ H' := by
  classical
  obtain ⟨G, x, S, C, v, w₀, d, hAdj, ⟨u₀, hu₀⟩, hS, hC, _, ⟨_, _, _, htile⟩, hpath⟩ :=
    exists_common_source_shifts_of_bounded_transverse_walk hn A H h w B hproper
      hinf hcoset hcenter hactive hstep
  obtain ⟨H', h', hproper', hv, hw, hd⟩ := htile.exists_proper_height
  let A' := hC.toFinset.image center
  have hA' (u : Vertex A H) (hu : u ∈ C) : center u ∈ A' :=
    Finset.mem_image_of_mem center (hC.mem_toFinset.2 hu)
  let R := cosetAdj n x r A' H'
  let start : ℂ × ℂ := (center u₀, u₀.2.2)
  let P : Set ℂ := {z | z ∈ H' ∧ ∃ u ∈ S, ReflTransGen R start (z + center u, u.2.2)}
  have hP : P.Infinite := by
    refine infinite_of_closed_under_parallelogram_shifts htile.exists_smul_add_smul
      htile.nat_smul_ne (P := P) ?_ ?_
    · exact ⟨H'.zero_mem, u₀, hu₀, by simpa only [zero_add] using ReflTransGen.refl⟩
    intro α β hα hβ hz
    let z := α • (v : ℂ) + β • (w₀ : ℂ)
    obtain ⟨hzH, u, hu, hreach⟩ := hz
    have hshift (g : H) (hg : g ∈ ({-v, -w₀, d} : Set H)) (hgH : (g : ℂ) ∈ H') :
        z + (g : ℂ) ∈ P := by
      obtain ⟨u', hu', hp⟩ := hpath α hα β hβ u hu g hg
      refine ⟨H'.add_mem hzH hgH, u', hu', hreach.trans ?_⟩
      have htarget : center (u'.1, u'.2.1 + g, u'.2.2) = (g : ℂ) + center u' := by
        simp only [CosetWalk.center, AddSubgroup.coe_add]
        abel
      simpa only [htarget, ← add_assoc] using reflTransGen_cosetAdj_of_path hAdj hA' hzH hp
    refine ⟨?_, ?_, hshift d (by simp) hd⟩
    · simpa only [AddSubgroup.coe_neg, ← sub_eq_add_neg] using
        hshift (-v) (by simp) (H'.neg_mem hv)
    · simpa only [AddSubgroup.coe_neg, ← sub_eq_add_neg] using
        hshift (-w₀) (by simp) (H'.neg_mem hw)
  have hreach : {y | ReflTransGen R start y}.Infinite := by
    intro hfin
    let displacement (t : (ℂ × ℂ) × Vertex A H) := t.1.1 - center t.2
    refine hP (((hfin.prod hS).image displacement).subset ?_)
    rintro z ⟨_, u, hu, hp⟩
    exact ⟨((z + center u, u.2.2), u), ⟨hp, hu⟩, add_sub_cancel_right z (center u)⟩
  have hfinite (u : ℂ × ℂ) : {y | R u y}.Finite := by
    refine (SwitchWalk.finite_targets hn u).subset ?_
    rintro y ⟨_, ⟨_, hc, _⟩, hk⟩
    exact ⟨hc, hk⟩
  obtain ⟨f, _, hfinj, hf⟩ := SwitchWalk.exists_injective_walk hfinite hreach
  let a' (i : ℕ) := (f i).1
  let c' (i : ℕ) := (f i).2
  have hc' (i : ℕ) : c' i ∈ DiskCenter := (hf i).1.2.1
  refine ⟨x, a', c', A', H', h', hproper', hfinj, ?_, hc', fun i ↦ (hf i).1.1,
    fun i ↦ (hf i).2.2, ?_, fun i ↦ (hf i).1.2.2⟩
  · intro hfin
    refine infinite_range_of_injective hfinj
      ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hc' i⟩
  · intro i hc
    obtain ⟨m, hm⟩ := (hf i).2.2
    change Letter.factor n .a ^ m * (a' (i + 1) - a' i) = c' (i + 1) - c' i at hm
    rw [hc, sub_self] at hm
    have hq : Letter.factor n .a ^ m ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have ha := sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_left hq)
    exact Nat.succ_ne_self i (hfinj (Prod.ext ha hc))

end TDCSG.CriticalRadius
