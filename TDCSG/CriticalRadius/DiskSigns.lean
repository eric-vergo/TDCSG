/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.ThinAnnulus

/-!
# Perturbations of common-radius disk tests

For two disjoint finite families of centers, consider points weakly inside the first
family of disks and weakly outside the second. If a point cannot be approximated by
points satisfying all comparisons strictly, two of its contacts are antipodal or three
are distinct. With algebraic centers this can happen at only finitely many algebraic radii.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

namespace TDCSG.CriticalRadius

variable {A B S : Set ℂ} {p : ℂ} {r : ℝ}

/-- The midpoint of two nonopposite vectors of norm `r` is within distance `r` of each.
For a single vector use the same vector twice. -/
private theorem exists_contact_direction {v : ℂ → ℂ} (hv : ∀ a ∈ S, ‖v a‖ = r)
    (hop : ∀ a ∈ S, ∀ b ∈ S, v a ≠ -v b)
    (hthree : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ d : ℂ, ∀ a ∈ S, ‖v a - d‖ < r := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha, b, hb, hsub⟩ : ∃ a ∈ S, ∃ b ∈ S, ∀ c ∈ S, c = a ∨ c = b := by
    rcases hS.exists_eq_singleton_or_nontrivial with ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩
    · exact ⟨a, rfl, a, rfl, by simp⟩
    refine ⟨a, ha, b, hb, fun c hc ↦ ?_⟩
    by_contra! hne
    exact hthree ⟨a, ha, b, hb, c, hc, hab, hne.1.symm, hne.2.symm⟩
  have hleft : ‖v a - midpoint ℝ (v a) (v b)‖ < r := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, ← one_div,
      show v a - (1 / 2 : ℝ) • (v a + v b) = (1 / 2 : ℝ) • (v a + -v b) by module,
      ← hv a ha]
    exact (norm_midpoint_lt_iff (by rw [norm_neg, hv a ha, hv b hb])).2 (hop a ha b hb)
  refine ⟨midpoint ℝ (v a) (v b), fun c hc ↦ ?_⟩
  rcases hsub c hc with rfl | rfl
  · exact hleft
  · rw [← dist_eq_norm, ← dist_left_midpoint_eq_dist_right_midpoint, dist_eq_norm]
    exact hleft

private theorem eventually_norm_sub_smul_lt {x d : ℂ} (hx : ‖x‖ = r) (hd : ‖x - d‖ < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖x - t • d‖ < r := by
  have hne : x ≠ x - d := fun h ↦ hd.ne ((congrArg norm h).symm.trans hx)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [show x - t • d = (1 - t) • x + t • (x - d) by module]
  exact norm_combo_lt_of_ne hx.le hd.le hne (sub_pos.2 ht.2) ht.1 (sub_add_cancel _ _)

/-- Failure of local strict perturbation forces an antipodal pair or three distinct
contacts. At radius zero a contact is its own antipode. -/
theorem exists_antipodal_pair_or_three_contacts_of_not_mem_closure_strict_disk_signs
    (hA : A.Finite) (hB : B.Finite) (hd : Disjoint A B)
    (hpa : ∀ a ∈ A, dist p a ≤ r) (hpb : ∀ b ∈ B, r ≤ dist p b)
    (h : p ∉ closure {q | (∀ a ∈ A, dist q a < r) ∧ ∀ b ∈ B, r < dist q b}) :
    let C := (A ∪ B) ∩ sphere p r
    (∃ a ∈ C, ∃ b ∈ C, a + b = 2 * p) ∨
      ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  intro C
  by_contra hbad
  obtain ⟨hanti, hthree⟩ := not_or.1 hbad
  -- Reverse the vectors of the outside contacts, so one direction works for both signs.
  let v (a : ℂ) := if a ∈ A then a - p else p - a
  have hv (a : ℂ) (ha : a ∈ C) : ‖v a‖ = r := by
    dsimp only [v]
    split <;> rw [← dist_eq_norm]
    · exact mem_sphere.1 ha.2
    · exact mem_sphere'.1 ha.2
  have hop (a : ℂ) (ha : a ∈ C) (b : ℂ) (hb : b ∈ C) : v a ≠ -v b := by
    intro he
    dsimp only [v] at he
    split_ifs at he with ha' hb' hb'
    · exact hanti ⟨a, ha, b, hb, by linear_combination he⟩
    · exact hb' ((show a = b by linear_combination he) ▸ ha')
    · exact ha' ((show b = a by linear_combination he) ▸ hb')
    · exact hanti ⟨a, ha, b, hb, by linear_combination -he⟩
  obtain ⟨d, hdir⟩ := exists_contact_direction hv hop hthree
  have ht : Tendsto (fun t : ℝ ↦ p + t • d) (𝓝[>] 0) (𝓝 p) := by
    have ht₀ : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := p)).add (ht₀.smul (tendsto_const_nhds (x := d)))
  apply h
  refine mem_closure_of_tendsto ht
    (Eventually.and (hA.eventually_all.2 ?_) (hB.eventually_all.2 ?_))
  · intro a ha
    rcases (hpa a ha).lt_or_eq with hlt | he
    · exact (ht.dist tendsto_const_nhds).eventually_lt_const hlt
    have hc : a ∈ C := ⟨Or.inl ha, mem_sphere'.2 he⟩
    filter_upwards [eventually_norm_sub_smul_lt (hv a hc) (hdir a hc)] with t ht'
    rw [dist_comm, dist_eq_norm, ← sub_sub]
    simpa only [v, ite_eq_left ha] using ht'
  · intro b hb
    rcases (hpb b hb).lt_or_eq with hlt | he
    · exact (ht.dist tendsto_const_nhds).eventually_const_lt hlt
    have hc : b ∈ C := ⟨Or.inr hb, mem_sphere'.2 he.symm⟩
    filter_upwards [eventually_norm_sub_smul_lt (hv b hc) (hdir b hc)] with t ht'
    have hvb : v b = p - b := ite_eq_right (disjoint_right.1 hd hb)
    rw [dist_eq_norm, add_sub_right_comm, ← hvb]
    have hsum := norm_add_le (v b - t • d) (v b + t • d)
    rw [show v b - t • d + (v b + t • d) = 2 * v b by ring, norm_mul,
      Complex.norm_ofNat, hv b hc] at hsum
    linarith only [hsum, ht']

/-- At a transcendental radius, any finite, disjoint family of weak disk tests
with algebraic centers can be made strict by arbitrarily small perturbations. -/
theorem mem_closure_strict_disk_signs (hr : ¬ IsAlgebraic ℚ r)
    (hA : A.Finite) (hB : B.Finite) (hd : Disjoint A B)
    (ha : ∀ a ∈ A, IsAlgebraic ℚ a) (hb : ∀ b ∈ B, IsAlgebraic ℚ b)
    (hpa : ∀ a ∈ A, dist p a ≤ r) (hpb : ∀ b ∈ B, r ≤ dist p b) :
    p ∈ closure {q | (∀ a ∈ A, dist q a < r) ∧ ∀ b ∈ B, r < dist q b} := by
  by_contra h
  have halg {a : ℂ} (hc : a ∈ (A ∪ B) ∩ sphere p r) : IsAlgebraic ℚ a :=
    hc.1.elim (ha a) (hb a)
  rcases exists_antipodal_pair_or_three_contacts_of_not_mem_closure_strict_disk_signs
    hA hB hd hpa hpb h with ⟨a, ha', b, hb', hanti⟩ | ⟨a, ha', b, hb', c, hc, hab, hac, hbc⟩
  · exact hr (isAlgebraic_radius_of_antipodal (halg ha') (halg hb') ha'.2 hanti)
  · exact hr (isAlgebraic_radius_of_three_points (halg ha') (halg hb') (halg hc)
      hab hac hbc ha'.2 hb'.2 hc.2)

/-- A finite collection of centers has only finitely many radii at which any choice of
disjoint inside and outside tests can obstruct local strict perturbation. -/
theorem finite_not_mem_closure_strict_disk_signs (hS : S.Finite) :
    {r : ℝ | ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ ∃ p : ℂ,
      (∀ a ∈ A, dist p a ≤ r) ∧ (∀ b ∈ B, r ≤ dist p b) ∧
      p ∉ closure {q | (∀ a ∈ A, dist q a < r) ∧ ∀ b ∈ B, r < dist q b}}.Finite := by
  let P (a b : ℂ) := {r : ℝ | ∃ p : ℂ, a ∈ sphere p r ∧ a + b = 2 * p}
  let T (a b c : ℂ) := {r : ℝ | a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ p : ℂ, a ∈ sphere p r ∧ b ∈ sphere p r ∧ c ∈ sphere p r}
  have hP (a b : ℂ) : (P a b).Finite := by
    apply Subsingleton.finite
    rintro r ⟨p, hp, he⟩ s ⟨q, hq, he'⟩
    have hpq := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (he.symm.trans he')
    subst q
    exact (mem_sphere.1 hp).symm.trans (mem_sphere.1 hq)
  have hT (a b c : ℂ) : (T a b c).Finite := by
    apply Subsingleton.finite
    rintro r ⟨hab, hac, hbc, p, ha, hb, hc⟩ s ⟨-, -, -, q, ha', hb', hc'⟩
    have he := sphere_eq_of_three_points hab hac hbc ha hb hc ha' hb' hc'
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← diam_sphere_eq p (nonneg_of_mem_sphere ha),
      ← diam_sphere_eq q (nonneg_of_mem_sphere ha'), he]
  refine (hS.biUnion fun a _ ↦ hS.biUnion fun b _ ↦
    (hP a b).union (hS.biUnion fun c _ ↦ hT a b c)).subset ?_
  rintro r ⟨A, hA, B, hB, hd, p, hpa, hpb, h⟩
  have hsub := union_subset hA hB
  rcases exists_antipodal_pair_or_three_contacts_of_not_mem_closure_strict_disk_signs
    (hS.subset hA) (hS.subset hB) hd hpa hpb h with
    ⟨a, ha, b, hb, hanti⟩ | ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  · exact mem_biUnion (hsub ha.1) (mem_biUnion (hsub hb.1) (Or.inl ⟨p, ha.2, hanti⟩))
  · exact mem_biUnion (hsub ha.1) (mem_biUnion (hsub hb.1)
      (Or.inr (mem_biUnion (hsub hc.1) ⟨hab, hac, hbc, p, ha.2, hb.2, hc.2⟩)))

/-- Near a transcendental radius, local strict perturbation works uniformly for all
choices of disjoint inside and outside tests from a finite set of algebraic centers. -/
theorem eventually_mem_closure_strict_disk_signs_of_subsets (hr : ¬ IsAlgebraic ℚ r)
    (hS : S.Finite) (ha : ∀ a ∈ S, IsAlgebraic ℚ a) :
    ∀ᶠ s in 𝓝 r, ∀ A ⊆ S, ∀ B ⊆ S, Disjoint A B → ∀ p : ℂ,
      (∀ a ∈ A, dist p a ≤ s) → (∀ b ∈ B, s ≤ dist p b) →
        p ∈ closure {q | (∀ a ∈ A, dist q a < s) ∧ ∀ b ∈ B, s < dist q b} := by
  have hopen := (finite_not_mem_closure_strict_disk_signs hS).isClosed.isOpen_compl
  refine (hopen.eventually_mem (x := r) ?_).mono ?_
  · rintro ⟨A, hA, B, hB, hd, p, hpa, hpb, h⟩
    exact h (mem_closure_strict_disk_signs hr (hS.subset hA) (hS.subset hB) hd
      (fun a h ↦ ha a (hA h)) (fun b h ↦ ha b (hB h)) hpa hpb)
  · intro s hs A hA B hB hd p hpa hpb
    by_contra h
    exact hs ⟨A, hA, B, hB, hd, p, hpa, hpb, h⟩

/-- When local strict perturbation fails, any conjugation-closed field containing the
contact centers contains the point and the squared radius. -/
theorem center_and_radius_sq_mem_of_not_mem_closure_strict_disk_signs
    {K : IntermediateField ℚ ℂ} (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K)
    (hA : A.Finite) (hB : B.Finite) (hd : Disjoint A B) (hK : (A ∪ B) ∩ sphere p r ⊆ K)
    (hpa : ∀ a ∈ A, dist p a ≤ r) (hpb : ∀ b ∈ B, r ≤ dist p b)
    (h : p ∉ closure {q | (∀ a ∈ A, dist q a < r) ∧ ∀ b ∈ B, r < dist q b}) :
    p ∈ K ∧ (r : ℂ) ^ 2 ∈ K := by
  have hsq {a : ℂ} (ha : a ∈ (A ∪ B) ∩ sphere p r) (hp : p ∈ K) : (r : ℂ) ^ 2 ∈ K := by
    rw [← mem_sphere.1 ha.2, dist_eq_norm, ← mul_conj']
    have hu := K.sub_mem (hK ha) hp
    exact K.mul_mem hu (hconj hu)
  rcases exists_antipodal_pair_or_three_contacts_of_not_mem_closure_strict_disk_signs
    hA hB hd hpa hpb h with ⟨a, ha, b, hb, hanti⟩ | ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  · have hp : p ∈ K := by
      rw [show p = (a + b) / 2 by
        apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
        linear_combination -hanti]
      exact K.div_mem (K.add_mem (hK ha) (hK hb)) (natCast_mem _ 2)
    exact ⟨hp, hsq ha hp⟩
  · have hp := center_mem_of_three_points hconj (hK ha) (hK hb) (hK hc)
      hab hac hbc ha.2 hb.2 hc.2
    exact ⟨hp, hsq ha hp⟩

end TDCSG.CriticalRadius

end
