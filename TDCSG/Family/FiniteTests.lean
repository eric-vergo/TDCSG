/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ChordReach
public import TDCSG.Family.Separation

/-!
# Finite isolation by disk tests

At a transcendental radius, every finite set of conjugate disk tests has the same answers
at distinct points arbitrarily close to any seed. The active tests along finitely many words
pull back to disks with algebraic centers. An enclosing disk of smaller radius gives room
to perturb the seed, while the inactive tests persist on an open neighborhood.
-/

@[expose] public section

open Complex Equiv Filter Metric Set
open TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Family

/-- A finite set of conjugate disk tests isolates a point when the test answers determine
that point among all complex numbers. -/
def FinitelyIsolated (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
    ∀ q : ℂ, (∀ t ∈ T, t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r q) → q = p

/-- An inactive letter fixes a point outside its disk. -/
private theorem letter_perm_apply_of_notMem {n : ℕ} {r : ℝ} {l : Letter} {z : ℂ}
    (hz : z ∉ closedBall l.center r) : l.perm n r z = z := by
  have hfix : diskPerm n l.center r z = z := diskRotation_of_notMem hz
  cases l
  · exact hfix
  · exact Perm.inv_eq_iff_eq.mpr hfix.symm
  · exact hfix
  · exact Perm.inv_eq_iff_eq.mpr hfix.symm

/-- For a nonzero rotation order, each letter's rotation factor is algebraic. -/
private theorem isAlgebraic_letter_factor {n : ℕ} (hn : n ≠ 0) (l : Letter) :
    IsAlgebraic ℚ (l.factor n) := by
  have h : IsAlgebraic ℚ (exp (-(2 * Real.pi * I / n))) :=
    isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  have hinv : IsAlgebraic ℚ (exp (2 * Real.pi * I / n)) := by
    simpa only [← exp_neg, neg_neg] using h.inv
  cases l <;> assumption

/-- A pulled-back disk test requires one algebraic center if it is active, and holds on a
neighborhood with no center constraint if it is inactive. -/
private theorem exists_affine_disk_support {u b c p : ℂ} {r : ℝ}
    (hu : ‖u‖ = 1) (hua : IsAlgebraic ℚ u) (hba : IsAlgebraic ℚ b) (hca : IsAlgebraic ℚ c) :
    ∃ D : Finset ℂ, (∀ a ∈ D, IsAlgebraic ℚ a) ∧ (D : Set ℂ) ⊆ closedBall p r ∧
      ∀ᶠ q in 𝓝 p, (D : Set ℂ) ⊆ closedBall q r →
        (u * p + b ∈ closedBall c r ↔ u * q + b ∈ closedBall c r) := by
  classical
  by_cases hp : u * p + b ∈ closedBall c r
  · let a := (c - b) / u
    have ha : IsAlgebraic ℚ a := by
      dsimp only [a]
      rw [div_eq_mul_inv]
      exact (hca.sub hba).mul hua.inv
    have hmem (q : ℂ) : u * q + b ∈ closedBall c r ↔ a ∈ closedBall q r := by
      rw [mem_closedBall, mem_closedBall, dist_affine_eq_dist_pullback hu,
        dist_comm q ((c - b) / u)]
    refine ⟨{a}, ?_, ?_, Eventually.of_forall fun q hq ↦ ?_⟩
    · intro x hx
      rcases Finset.mem_singleton.mp hx with rfl
      exact ha
    · simpa only [Finset.coe_singleton, singleton_subset_iff] using (hmem p).mp hp
    · exact ⟨fun _ ↦ (hmem q).mpr (hq (by simp)), fun _ ↦ hp⟩
  · have hcont : Continuous (fun q : ℂ ↦ u * q + b) := by fun_prop
    have he : ∀ᶠ q in 𝓝 p, u * q + b ∉ closedBall c r :=
      (isClosed_closedBall.isOpen_compl.preimage hcont).eventually_mem hp
    refine ⟨∅, by simp, by simp, he.mono fun q hq _ ↦ ?_⟩
    simp [hp, hq]

/-- A word agrees with an affine isometry at all nearby points whose disks contain its finite
set of algebraic centers. -/
private theorem exists_word_affine_support {n : ℕ} (hn : n ≠ 0) (r : ℝ) (p : ℂ)
    (w : List Letter) :
    ∃ (u b : ℂ) (K : Finset ℂ), ‖u‖ = 1 ∧ IsAlgebraic ℚ u ∧ IsAlgebraic ℚ b ∧
      (∀ a ∈ K, IsAlgebraic ℚ a) ∧ (K : Set ℂ) ⊆ closedBall p r ∧
      ∀ᶠ q in 𝓝 p, (K : Set ℂ) ⊆ closedBall q r → applyWord n r w q = u * q + b := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨1, 0, ∅, norm_one, isAlgebraic_one, isAlgebraic_zero, by simp, by simp,
      Eventually.of_forall fun q _ ↦ by simp [applyWord]⟩
  | append_singleton w l ih =>
    obtain ⟨u, b, K, hu, hua, hba, hKa, hKp, hword⟩ := ih
    have hca : IsAlgebraic ℚ l.center :=
      isAlgebraic_of_mem_centers (by cases l <;> simp [Letter.center])
    obtain ⟨D, hDa, hDp, htest⟩ :=
      exists_affine_disk_support (p := p) (r := r) hu hua hba hca
    let v := if u * p + b ∈ closedBall l.center r then l.factor n else 1
    let d := if u * p + b ∈ closedBall l.center r then l.center - v * l.center else 0
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      split_ifs <;> simp [Letter.norm_factor]
    have hva : IsAlgebraic ℚ v := by
      dsimp only [v]
      split_ifs
      · exact isAlgebraic_letter_factor hn l
      · exact isAlgebraic_one
    have hda : IsAlgebraic ℚ d := by
      dsimp only [d]
      split_ifs
      · exact hca.sub (hva.mul hca)
      · exact isAlgebraic_zero
    refine ⟨v * u, v * b + d, K ∪ D, by simp [hv, hu], hva.mul hua, (hva.mul hba).add hda,
      ?_, by simpa only [Finset.coe_union, union_subset_iff] using And.intro hKp hDp, ?_⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (hKa a) (hDa a)
    · filter_upwards [hword, htest] with q hqw hqt
      intro hq
      have hsub : (K : Set ℂ) ⊆ closedBall q r ∧ (D : Set ℂ) ⊆ closedBall q r := by
        simpa only [Finset.coe_union, union_subset_iff] using hq
      rw [applyWord_append, hqw hsub.1]
      change l.perm n r (u * q + b) = (v * u) * q + (v * b + d)
      by_cases hp : u * p + b ∈ closedBall l.center r
      · rw [Letter.perm_apply_of_mem ((hqt hsub.2).mp hp)]
        simp only [v, d, ite_eq_left hp, Letter.glob]
        ring
      · rw [letter_perm_apply_of_notMem (fun hm ↦ hp ((hqt hsub.2).mpr hm))]
        simp [v, d, hp]

/-- An individual conjugate disk test has a finite algebraic support near the seed. -/
private theorem exists_diskTest_support {n : ℕ} (hn : n ≠ 0) (r : ℝ) (p : ℂ)
    (t : GG n n r r × ({leftCenter, rightCenter} : Set ℂ)) :
    ∃ K : Finset ℂ, (∀ a ∈ K, IsAlgebraic ℚ a) ∧ (K : Set ℂ) ⊆ closedBall p r ∧
      ∀ᶠ q in 𝓝 p, (K : Set ℂ) ⊆ closedBall q r →
        (t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r q) := by
  classical
  obtain ⟨w, hw⟩ := exists_applyWord_eq t.1.property
  obtain ⟨u, b, K, hu, hua, hba, hKa, hKp, hword⟩ := exists_word_affine_support hn r p w
  obtain ⟨D, hDa, hDp, htest⟩ := exists_affine_disk_support (p := p) (r := r) hu hua hba
    (isAlgebraic_of_mem_centers t.2.property)
  refine ⟨K ∪ D, ?_, by simpa only [Finset.coe_union, union_subset_iff] using And.intro hKp hDp, ?_⟩
  · intro a ha
    exact (Finset.mem_union.mp ha).elim (hKa a) (hDa a)
  · filter_upwards [hword, htest] with q hqw hqt
    intro hq
    have hsub : (K : Set ℂ) ⊆ closedBall q r ∧ (D : Set ℂ) ⊆ closedBall q r := by
      simpa only [Finset.coe_union, union_subset_iff] using hq
    change ((t.1 : Perm ℂ) p ∈ closedBall (t.2 : ℂ) r ↔
      (t.1 : Perm ℂ) q ∈ closedBall (t.2 : ℂ) r)
    rw [← hw p, ← hw q, hword.self_of_nhds hKp, hqw hsub.1]
    exact hqt hsub.2

/-- If a set admits a strictly smaller enclosing disk, its radius-`r` disk can be moved
away from its center by an arbitrarily small amount. -/
private theorem exists_nearby_enclosing_center {A : Set ℂ} {p b : ℂ} {r s ε : ℝ}
    (hA : A ⊆ closedBall p r) (hB : A ⊆ closedBall b s) (hs : s < r) (hε : 0 < ε) :
    ∃ q ∈ ball p ε, q ≠ p ∧ A ⊆ closedBall q r := by
  obtain ⟨c, hcp, hc⟩ : ∃ c : ℂ, c ≠ p ∧ A ⊆ closedBall c r := by
    by_cases hbp : b = p
    · subst b
      let d := (r - s) / 2
      have hd : 0 < d := half_pos (sub_pos.mpr hs)
      have hdist : dist (p + (d : ℂ)) p = d := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hd.le]
      refine ⟨p + (d : ℂ), dist_pos.mp (hdist.symm ▸ hd), ?_⟩
      intro a ha
      have hle := dist_triangle a p (p + (d : ℂ))
      rw [dist_comm p, hdist] at hle
      have hpa := mem_closedBall.mp (hB ha)
      apply mem_closedBall.mpr
      dsimp only [d] at hle
      linarith
    · exact ⟨b, hbp, hB.trans (closedBall_subset_closedBall hs.le)⟩
  have hdist : 0 < dist c p := dist_pos.mpr hcp
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one (div_pos hε hdist))
  obtain ⟨ht₁, htε⟩ := lt_min_iff.mp ht'
  let q : ℂ := p + t • (c - p)
  have hdq : dist q p = t * dist c p := by
    rw [dist_eq_norm, show q - p = t • (c - p) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg ht.le, ← dist_eq_norm]
  refine ⟨q, mem_ball.mpr (hdq ▸ (lt_div_iff₀ hdist).mp htε),
    dist_pos.mp (hdq ▸ mul_pos ht hdist), ?_⟩
  intro a ha
  apply mem_closedBall_comm.mpr
  exact (convex_closedBall a r).add_smul_sub_mem
    (mem_closedBall_comm.mp (hA ha)) (mem_closedBall_comm.mp (hc ha)) ⟨ht.le, ht₁.le⟩

/-- Any finite collection of tests at a transcendental radius has the same answers at a
distinct point in every open ball about the seed. -/
theorem exists_ne_mem_ball_diskTestSignature_of_not_isAlgebraic {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hr : 0 < r) (htr : ¬ IsAlgebraic ℚ r)
    (T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ ball p ε, q ≠ p ∧
      ∀ t ∈ T, t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r q := by
  classical
  choose K hKa hKp htest using fun t : T ↦ exists_diskTest_support hn r p t.1
  let A : Finset ℂ := Finset.univ.biUnion K
  have hAmem {a : ℂ} : a ∈ A ↔ ∃ t : T, a ∈ K t := by simp [A]
  have hAalg (a : ℂ) (ha : a ∈ A) : IsAlgebraic ℚ a := by
    obtain ⟨t, ht⟩ := hAmem.mp ha
    exact hKa t a ht
  have hAp : (A : Set ℂ) ⊆ closedBall p r := by
    intro a ha
    obtain ⟨t, ht⟩ := hAmem.mp ha
    exact hKp t ht
  have hsmaller : ∃ s < r, ∃ b : ℂ, (A : Set ℂ) ⊆ closedBall b s := by
    by_contra! h
    have hleast : IsLeast {s : ℝ | ∃ b : ℂ, (A : Set ℂ) ⊆ closedBall b s} r :=
      ⟨⟨p, hAp⟩, fun s ⟨b, hb⟩ ↦ le_of_not_gt fun hs ↦ h s hs b hb⟩
    exact htr (isAlgebraic_of_isLeast_enclosing_radius (Finset.finite_toSet A).isCompact
      hAp hleast (fun a ha ↦ hAalg a ha.1))
  obtain ⟨s, hs, b, hAb⟩ := hsmaller
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.eventually_all.mpr htest)
  have hAb₀ := hAb.trans (closedBall_subset_closedBall (le_max_left s 0))
  obtain ⟨q, hq, hqp, hqA⟩ :=
    exists_nearby_enclosing_center hAp hAb₀ (max_lt_iff.mpr ⟨hs, hr⟩) (lt_min hδ hε)
  have hqδ : q ∈ ball p δ := ball_subset_ball (min_le_left δ ε) hq
  refine ⟨q, ball_subset_ball (min_le_right δ ε) hq, hqp, fun t ht ↦ ?_⟩
  exact hnear q hqδ ⟨t, ht⟩ (fun a ha ↦ hqA (hAmem.mpr ⟨⟨t, ht⟩, ha⟩))

/-- A positive radius at which finitely many disk tests isolate a point is algebraic. -/
theorem isAlgebraic_of_finitelyIsolated {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hr : 0 < r) (hp : FinitelyIsolated n r p) : IsAlgebraic ℚ r := by
  by_contra htr
  obtain ⟨T, hT⟩ := hp
  obtain ⟨q, _, hqp, hq⟩ :=
    exists_ne_mem_ball_diskTestSignature_of_not_isAlgebraic hn hr htr T zero_lt_one
  exact hqp (hT q hq)

end TDCSG.Family

end
