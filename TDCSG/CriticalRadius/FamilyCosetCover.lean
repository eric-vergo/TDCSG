/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineDegree
public import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.ForMathlib.FiniteWord

/-!
# Finite families of cosets covering a switch walk

An infinite switch walk covered by finitely many cosets of possibly different subgroups
can be replaced by an infinite switch walk covered by finitely many cosets of one of those
subgroups. The replacement uses the same radius. It comes from a word of displacements and
disk labels in which one original coset label has bounded gaps. At the critical radius, the
degree bounds apply if each subgroup has a proper integer height.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

private theorem finite_range_add_sub {G : Type*} [AddCommGroup G] {a : ℕ → G}
    (ha : (range fun j ↦ a (j + 1) - a j).Finite) (m : ℕ) :
    (range fun j ↦ a (j + m) - a j).Finite := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine (ha.image2 (· + ·) ih).subset ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨_, mem_range_self (j + m), _, mem_range_self j, by
      simp only [sub_add_sub_cancel, Nat.add_succ]⟩

private theorem exists_phase_of_prefix_translates {a x : ℕ → ℂ} {r : ℝ} {p : ℂ}
    (hx : ∀ j, dist p (x j) ≤ r)
    (hprefix : ∀ m, ∃ s : ℕ, ∀ j ≤ m, a j = x (s + j) - x s) :
    ∃ q : ℂ, ∀ j, dist q (a j) ≤ r := by
  let S (m : ℕ) : Set ℂ := ⋂ j ≤ m, closedBall (a j) r
  have hclosed (m : ℕ) : IsClosed (S m) := isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_closedBall
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun m _ h ↦ mem_iInter₂.2 fun j hj ↦ mem_iInter₂.1 h j (hj.trans (Nat.le_succ _)))
    (fun m ↦ by
      obtain ⟨s, hs⟩ := hprefix m
      refine ⟨p - x s, mem_iInter₂.2 fun j hj ↦ ?_⟩
      rw [mem_closedBall, hs j hj, dist_sub_right]
      exact hx (s + j))
    ((isCompact_closedBall (a 0) r).of_isClosed_subset (hclosed 0) fun _ h ↦
      mem_iInter₂.1 h 0 le_rfl) hclosed
  exact ⟨q, fun j ↦ mem_closedBall.1 (mem_iInter₂.1 (mem_iInter.1 hq j) j le_rfl)⟩

/-- A finite cover of an infinite-range switch walk by cosets of arbitrary subgroups
supplies an infinite-range switch walk, at the same radius, in finitely many cosets of
one of those subgroups. -/
theorem exists_infinite_switch_walk_of_finite_family_coset_cover {n : ℕ} (hn : n ≠ 0)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ)
    {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcover : ∀ j, ∃ i, a j - b i ∈ H i)
    (hcenter : ∀ j, c j ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ j, dist p (a j) ≤ r)
    (hstep : ∀ j, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (j + 1) - a j) = c (j + 1) - c j) :
    ∃ (i : ι) (A : Finset ℂ) (p' : ℂ) (a' c' : ℕ → ℂ), (range a').Infinite ∧
      (∀ j, ∃ z ∈ A, ∃ u : H i, a' j = z + (u : ℂ)) ∧
      (∀ j, c' j ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ j, dist p' (a' j) ≤ r) ∧
      ∀ j, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a' (j + 1) - a' j) = c' (j + 1) - c' j := by
  classical
  obtain ⟨x, y, hinj, hrange, hxy⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hmatch (j : ℕ) : ∃ i, a i = x j ∧ c i = y j := by
    obtain ⟨i, hi⟩ := hrange (mem_range_self j)
    exact ⟨i, Prod.mk.inj hi⟩
  have hx (j : ℕ) : dist p (x j) ≤ r := by
    obtain ⟨i, hi, _⟩ := hmatch j
    rw [← hi]
    exact hactive i
  have hy (j : ℕ) : y j ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨i, _, hi⟩ := hmatch j
    rw [← hi]
    exact hcenter i
  have hxc (j : ℕ) : ∃ i, x j - b i ∈ H i := by
    obtain ⟨i, hi, _⟩ := hmatch j
    rw [← hi]
    exact hcover i
  choose label hlabel using hxc
  let d (j : ℕ) := x (j + 1) - x j
  let : Finite (range d) := (finite_range_switch_displacement hn hy hxy).to_subtype
  let w (j : ℕ) : range d × CosetWalk.DiskCenter × ι :=
    (⟨d j, mem_range_self j⟩, ⟨y j, hy j⟩, label j)
  obtain ⟨f, hprefix, hgap⟩ := exists_word_with_prefixes_and_bounded_color_gaps w
    (fun v ↦ v.2.2)
  let a' : ℕ → ℂ := Nat.rec 0 (fun j z ↦ z + (f j).1)
  let c' (j : ℕ) : ℂ := (f j).2.1
  let l (j : ℕ) : ι := (f j).2.2
  have htranslate {m s : ℕ} (hs : ∀ j ≤ m, f j = w (s + j)) {j : ℕ} (hj : j ≤ m) :
      a' j = x (s + j) - x s := by
    induction j with
    | zero => simp [a']
    | succ j ih =>
      have hj' : j ≤ m := (Nat.le_succ j).trans hj
      change a' j + ((f j).1 : ℂ) = x (s + (j + 1)) - x s
      rw [ih hj', hs j hj', Nat.add_succ]
      change x (s + j) - x s + (x (s + j + 1) - x (s + j)) = _
      abel
  have hc' (j : ℕ) : c' j ∈ ({leftCenter, rightCenter} : Set ℂ) := (f j).2.1.2
  have hcenter_eq {m s j : ℕ} (hs : ∀ j ≤ m, f j = w (s + j)) (hj : j ≤ m) :
      c' j = y (s + j) := congrArg (fun v ↦ (v.2.1 : ℂ)) (hs j hj)
  have hstep' (j : ℕ) : ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a' (j + 1) - a' j) = c' (j + 1) - c' j := by
    obtain ⟨s, hs⟩ := hprefix (j + 1)
    have hj := Nat.le_succ j
    rw [htranslate hs le_rfl, htranslate hs hj, hcenter_eq hs le_rfl, hcenter_eq hs hj,
      sub_sub_sub_cancel_right, Nat.add_succ]
    exact hxy (s + j)
  have hinj' : Function.Injective (fun j ↦ (a' j, c' j)) := by
    intro i j he
    obtain ⟨s, hs⟩ := hprefix (max i j)
    have hi := le_max_left i j
    have hj := le_max_right i j
    obtain ⟨ha, hc⟩ := Prod.mk.inj he
    rw [htranslate hs hi, htranslate hs hj, sub_left_inj] at ha
    rw [hcenter_eq hs hi, hcenter_eq hs hj] at hc
    exact Nat.add_left_cancel (hinj (Prod.ext ha hc))
  have hinf' : (range a').Infinite := by
    intro hfin
    apply infinite_range_of_injective hinj'
    refine (hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨mem_range_self j, hc' j⟩
  have hsame {i j : ℕ} (he : l i = l j) : a' i - a' j ∈ H (l i) := by
    obtain ⟨s, hs⟩ := hprefix (max i j)
    have hi := le_max_left i j
    have hj := le_max_right i j
    have hli : l i = label (s + i) := congrArg (fun v ↦ v.2.2) (hs i hi)
    have hlj : l j = label (s + j) := congrArg (fun v ↦ v.2.2) (hs j hj)
    have hlabels := hli.symm.trans (he.trans hlj)
    rw [htranslate hs hi, htranslate hs hj, sub_sub_sub_cancel_right, hli]
    have hjmem := hlabel (s + j)
    rw [← hlabels] at hjmem
    rw [← sub_sub_sub_cancel_right (x (s + i)) (x (s + j)) (b (label (s + i)))]
    exact (H _).sub_mem (hlabel (s + i)) hjmem
  obtain ⟨p', hp'⟩ := exists_phase_of_prefix_translates hx
    (fun m ↦ (hprefix m).imp fun _ hs j hj ↦ htranslate hs hj)
  obtain ⟨B, hB⟩ := hgap (l 0) (mem_range_self 0)
  let D := ⋃ k ∈ (Finset.range (B + 1) : Set ℕ), range (fun j ↦ a' (j + k) - a' j)
  have hD : D.Finite := (Finset.finite_toSet _).biUnion fun k _ ↦
    finite_range_add_sub (finite_range_switch_displacement hn hc' hstep') k
  let A := hD.toFinset.image (fun z ↦ a' 0 - z)
  refine ⟨l 0, A, p', a', c', hinf', fun j ↦ ?_, hc', hp', hstep'⟩
  obtain ⟨k, hk, hl⟩ := hB j
  change l (j + k) = l 0 at hl
  have hDjk : a' (j + k) - a' j ∈ D := mem_iUnion₂.2
    ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), mem_range_self j⟩
  have hsub := hsame hl
  rw [hl] at hsub
  refine ⟨a' 0 - (a' (j + k) - a' j), Finset.mem_image_of_mem _ (hD.mem_toFinset.2 hDjk),
    ⟨a' (j + k) - a' 0, hsub⟩, ?_⟩
  change a' j = a' 0 - (a' (j + k) - a' j) + (a' (j + k) - a' 0)
  abel

/-- A finite cover by cosets of subgroups each with a proper integer height forces the
critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_finite_family_coset_cover {n : ℕ} (hn : n ≠ 0)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (h : ∀ i, H i →+ ℤ)
    (hproper : ∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |h i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcover : ∀ j, ∃ i, a j - b i ∈ H i)
    (hcenter : ∀ j, c j ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ j, dist p (a j) ≤ criticalRadius n)
    (hstep : ∀ j, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (j + 1) - a j) = c (j + 1) - c j) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨i, A, p', a', c', hinf', hcover', hcenter', hactive', hstep'⟩ :=
    exists_infinite_switch_walk_of_finite_family_coset_cover hn H b hinf hcover
      hcenter hactive hstep
  exact isAlgebraic_criticalRadius_of_finite_coset_cover hn A (H i) (h i) (hproper i)
    hinf' hcover' hcenter' hactive' hstep'

/-- A finite cover by cosets of subgroups each with a proper integer height gives the
rotation-field degree bound for the squared radius and the rational degree bound for
the critical radius. -/
theorem criticalRadius_degree_bounds_of_finite_family_coset_cover {n : ℕ} (hn : n ≠ 0)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (h : ∀ i, H i →+ ℤ)
    (hproper : ∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |h i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcover : ∀ j, ∃ i, a j - b i ∈ H i)
    (hcenter : ∀ j, c j ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ j, dist p (a j) ≤ criticalRadius n)
    (hstep : ∀ j, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (j + 1) - a j) = c (j + 1) - c j) :
    IsIntegral (cyclotomicField n) ((criticalRadius n : ℂ) ^ 2) ∧
      (minpoly (cyclotomicField n) ((criticalRadius n : ℂ) ^ 2)).natDegree ≤ 2 ∧
      (minpoly ℚ (criticalRadius n)).natDegree ≤ 4 * Module.finrank ℚ (cyclotomicField n) := by
  obtain ⟨i, A, p', a', c', hinf', hcover', hcenter', hactive', hstep'⟩ :=
    exists_infinite_switch_walk_of_finite_family_coset_cover hn H b hinf hcover
      hcenter hactive hstep
  obtain ⟨hi, hd⟩ := isIntegral_and_natDegree_minpoly_criticalRadius_sq_le_two_of_finite_coset_cover
    hn A (H i) (h i) (hproper i) hinf' hcover' hcenter' hactive' hstep'
  exact ⟨hi, hd, natDegree_minpoly_criticalRadius_le_four_mul_finrank_of_finite_coset_cover
    hn A (H i) (h i) (hproper i) hinf' hcover' hcenter' hactive' hstep'⟩

end TDCSG.CriticalRadius

end
