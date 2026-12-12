/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundedTransverseWalk

/-!
# Field-valued centers from line contacts

At a fixed height, failure of transverse movement forces either a triple contact or
opposing pairs whose midpoint heights bracket the line. If the squared radius and the
centers lie in a field closed under conjugation, some double contact has its phase in
that field.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

/-- When there is no common transverse direction, either some phase has three distinct
contacts or two opposing pairs have midpoint heights on opposite sides of the line,
allowing equality at either side. -/
theorem exists_three_contacts_or_opposing_pairs_of_not_movable {S : Set ℂ} {y r : ℝ}
    (hmove : ¬ ∃ d : ℝ, Movable S y r d) :
    (∃ (x : ℝ) (a b c : ℂ), a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r ∧
      dist (linePoint x y) c = r) ∨
    ((∃ (x : ℝ) (a b : ℂ), a ∈ S ∧ b ∈ S ∧ a.re < x ∧ x < b.re ∧
        dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r ∧ (a.im + b.im) / 2 ≤ y) ∧
      (∃ (x : ℝ) (a b : ℂ), a ∈ S ∧ b ∈ S ∧ a.re < x ∧ x < b.re ∧
        dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r ∧ y ≤ (a.im + b.im) / 2)) := by
  classical
  by_cases htriple : ∃ (x : ℝ) (a b c : ℂ), a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist (linePoint x y) a = r ∧
      dist (linePoint x y) b = r ∧ dist (linePoint x y) c = r
  · exact Or.inl htriple
  have hcontacts (x : ℝ) {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hab : a ≠ b) (hda : dist (linePoint x y) a = r) (hdb : dist (linePoint x y) b = r)
      (hdc : dist (linePoint x y) c = r) : c = a ∨ c = b := by
    by_contra! hne
    exact htriple ⟨x, a, b, c, ha, hb, hc, hab, hne.1.symm, hne.2.symm, hda, hdb, hdc⟩
  have hpair (d : ℝ) : ∃ (x : ℝ) (a b : ℂ), a ∈ S ∧ b ∈ S ∧ a.re < x ∧ x < b.re ∧
      dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r ∧
        d * (a.im + b.im - 2 * y) ≤ 0 := by
    by_contra! hn
    exact hmove ⟨d, hcontacts, fun x _ _ ↦ hn x _ _⟩
  refine Or.inr ⟨?_, ?_⟩
  · obtain ⟨x, a, b, ha, hb, hax, hxb, hda, hdb, hm⟩ := hpair 1
    exact ⟨x, a, b, ha, hb, hax, hxb, hda, hdb, by linarith only [hm]⟩
  · obtain ⟨x, a, b, ha, hb, hax, hxb, hda, hdb, hm⟩ := hpair (-1)
    exact ⟨x, a, b, ha, hb, hax, hxb, hda, hdb, by linarith only [hm]⟩

/-- A field closed under conjugation contains the real part of each of its elements. -/
theorem ofReal_re_mem {K : IntermediateField ℚ ℂ} (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K)
    {z : ℂ} (hz : z ∈ K) : (z.re : ℂ) ∈ K := by
  have heq : (z + conj z) / 2 = (z.re : ℂ) := by
    rw [add_conj, ofReal_mul]
    push_cast
    ring
  rw [← heq]
  exact K.div_mem (K.add_mem hz (hconj hz)) (natCast_mem _ 2)

/-- A field closed under conjugation contains the imaginary part times `I` of each element. -/
theorem ofReal_im_mul_I_mem {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {z : ℂ} (hz : z ∈ K) : (z.im : ℂ) * I ∈ K := by
  rw [show (z.im : ℂ) * I = z - (z.re : ℂ) by linear_combination re_add_im z]
  exact K.sub_mem hz (ofReal_re_mem hconj hz)

/-- A field closed under conjugation contains the squared norms of its elements. -/
theorem ofReal_norm_sq_mem {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {z : ℂ} (hz : z ∈ K) : (‖z‖ : ℂ) ^ 2 ∈ K := by
  rw [← mul_conj']
  exact K.mul_mem hz (hconj hz)

/-- A field closed under conjugation contains squared distances between its elements. -/
theorem ofReal_dist_sq_mem {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    (dist a b : ℂ) ^ 2 ∈ K := by
  rw [dist_eq_norm]
  exact ofReal_norm_sq_mem hconj (K.sub_mem ha hb)

/-- A conjugation-closed field contains the midpoint height times `I` of two of its
elements. -/
theorem ofReal_midpoint_im_mul_I_mem {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) :
    (((a.im + b.im) / 2 : ℝ) : ℂ) * I ∈ K := by
  convert K.div_mem (K.add_mem (ofReal_im_mul_I_mem hconj ha) (ofReal_im_mul_I_mem hconj hb))
    (natCast_mem _ 2) using 1
  push_cast
  ring

/-- The squared displacement from the imaginary midpoint of two contacts is a nonzero
multiple of the difference between the squared radius and a constant. The multiplier
and the constant belong to any conjugation-closed field containing the contacts. -/
theorem exists_sq_sub_midpoint_im_mul_I_eq {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K)
    {x y r : ℝ} (hab : a.re ≠ b.re)
    (hda : dist (linePoint x y) a = r) (hdb : dist (linePoint x y) b = r) :
    ∃ A ∈ K, A ≠ 0 ∧ ∃ B ∈ K,
      ((y : ℂ) * I - (((a.im + b.im) / 2 : ℝ) : ℂ) * I) ^ 2 = -A * ((r : ℂ) ^ 2 - B) := by
  let d : ℂ := (dist a b : ℂ) ^ 2
  let e : ℂ := (a.re : ℂ) - (b.re : ℂ)
  have hd := ofReal_dist_sq_mem hconj ha hb
  have he := K.sub_mem (ofReal_re_mem hconj ha) (ofReal_re_mem hconj hb)
  have hne : a ≠ b := fun h ↦ hab (congrArg Complex.re h)
  refine ⟨e ^ 2 / d, K.div_mem (K.pow_mem he 2) hd, ?_, d / 4,
    K.div_mem hd (natCast_mem _ 4), ?_⟩
  · exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (fun h ↦ hab (ofReal_injective h))))
      (pow_ne_zero _ (ofReal_ne_zero.2 (dist_ne_zero.2 hne)))
  have heq : ((y - (a.im + b.im) / 2 : ℝ) : ℂ) ^ 2 = ((r : ℂ) ^ 2 - d / 4) * e ^ 2 / d := by
    dsimp only [d, e]
    exact_mod_cast sq_sub_midpoint_im_of_contacts hab hda hdb
  rw [← sub_mul, ← ofReal_sub, mul_pow, I_sq, mul_neg_one, heq, mul_div_assoc, neg_mul]
  exact congrArg Neg.neg (mul_comm _ _)

/-- If the centers and the squared radius lie in a field closed under complex conjugation,
failure of transverse movement forces a circle with center in the field and two distinct
contact points. -/
theorem exists_two_contacts_mem_of_not_movable {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {S : Set ℂ} (hS : S ⊆ K)
    {y r : ℝ} (hr : (r : ℂ) ^ 2 ∈ K) (hmove : ¬ ∃ d : ℝ, Movable S y r d) :
    ∃ p ∈ K, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist p a = r ∧ dist p b = r := by
  classical
  rcases exists_three_contacts_or_opposing_pairs_of_not_movable hmove with h | ⟨h₁, h₂⟩
  · obtain ⟨x, a, b, c, ha, hb, hc, hab, hac, hbc, hda, hdb, hdc⟩ := h
    have hsphere {z : ℂ} (hz : dist (linePoint x y) z = r) : z ∈ sphere (linePoint x y) r :=
      mem_sphere.2 ((dist_comm _ _).trans hz)
    exact ⟨linePoint x y, center_mem_of_three_points hconj (hS ha) (hS hb) (hS hc)
      hab hac hbc (hsphere hda) (hsphere hdb) (hsphere hdc), a, ha, b, hb, hab, hda, hdb⟩
  obtain ⟨x, a, b, ha, hb, hax, hxb, hda, hdb, hy₁⟩ := h₁
  obtain ⟨v, c, d, hc, hd, hcv, hvd, hdc, hdd, hy₂⟩ := h₂
  have htwo : (2 : ℂ) ∈ K := natCast_mem _ 2
  let M (a b : ℂ) : ℝ := (a.im + b.im) / 2
  let m (a b : ℂ) : ℂ := (M a b : ℂ) * I
  let u : ℂ := (y : ℂ) * I
  have hm {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : m a b ∈ K :=
    ofReal_midpoint_im_mul_I_mem hconj (hS ha) (hS hb)
  have hsq {a b : ℂ} {x : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a.re ≠ b.re)
      (hda : dist (linePoint x y) a = r) (hdb : dist (linePoint x y) b = r) :
      (u - m a b) ^ 2 ∈ K := by
    obtain ⟨A, hA, _, B, hB, heq⟩ := exists_sq_sub_midpoint_im_mul_I_eq hconj (hS ha) (hS hb)
      hab hda hdb
    change (u - m a b) ^ 2 = -A * ((r : ℂ) ^ 2 - B) at heq
    rw [heq]
    exact K.mul_mem (K.neg_mem hA) (K.sub_mem hr hB)
  have hab := (hax.trans hxb).ne
  have hu : u ∈ K := by
    by_cases hM : M a b = M c d
    · have hy : y = M a b := le_antisymm (hM ▸ hy₂) hy₁
      rw [show u = m a b by simp only [u, m, hy]]
      exact hm ha hb
    · have hmn : m a b ≠ m c d := by
        intro h
        exact hM (ofReal_injective (mul_right_cancel₀ I_ne_zero h))
      have hden : 2 * (m c d - m a b) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.2 hmn.symm)
      rw [show u = ((u - m a b) ^ 2 - (u - m c d) ^ 2 - (m a b) ^ 2 + (m c d) ^ 2) /
            (2 * (m c d - m a b)) by
        apply (eq_div_iff hden).2
        ring]
      exact K.div_mem
        (K.add_mem (K.sub_mem (K.sub_mem (hsq ha hb hab hda hdb)
          (hsq hc hd (hcv.trans hvd).ne hdc hdd)) (K.pow_mem (hm ha hb) 2))
          (K.pow_mem (hm hc hd) 2))
        (K.mul_mem htwo (K.sub_mem (hm hc hd) (hm ha hb)))
  have hx : (x : ℂ) ∈ K := by
    rw [(dist_eq_iff_eq_bisectorRe hab).1 (hda.trans hdb.symm)]
    have heq : ((bisectorRe a b y : ℝ) : ℂ) =
        ((a.re : ℂ) + (b.re : ℂ)) / 2 +
          (u - m a b) * ((a.im : ℂ) * I - (b.im : ℂ) * I) / ((a.re : ℂ) - (b.re : ℂ)) := by
      dsimp only [bisectorRe, u, m, M]
      push_cast
      rw [← sub_mul, ← sub_mul, mul_mul_mul_comm, ← pow_two, I_sq, mul_neg_one, neg_div,
        sub_eq_add_neg]
    rw [heq]
    have haRe := ofReal_re_mem hconj (hS ha)
    have hbRe := ofReal_re_mem hconj (hS hb)
    have him := K.sub_mem (ofReal_im_mul_I_mem hconj (hS ha)) (ofReal_im_mul_I_mem hconj (hS hb))
    exact K.add_mem (K.div_mem (K.add_mem haRe hbRe) htwo)
      (K.div_mem (K.mul_mem (K.sub_mem hu (hm ha hb)) him) (K.sub_mem haRe hbRe))
  exact ⟨linePoint x y, K.add_mem hx hu, a, ha, b, hb,
    fun h ↦ hab (congrArg Complex.re h), hda, hdb⟩

/-- A bounded transverse cover forces two critical contacts with a center in any
conjugation-closed field containing the rotation field and the squared critical radius. -/
theorem exists_two_contacts_criticalRadius_of_bounded_transverse_walk_of_le {n : ℕ} (hn : n ≠ 0)
    {K : IntermediateField ℚ ℂ} (hK : cyclotomicField n ≤ K)
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) (hr : (criticalRadius n : ℂ) ^ 2 ∈ K)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ p ∈ K, ∃ a ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ),
      a ≠ 0 ∧ ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n := by
  rcases exists_three_contacts_or_not_movable_of_bounded_transverse_walk hn A H h w B hproper
      hinf hcoset hcenter hactive hstep with
    ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ | ⟨w, hwD, hw, y, hy⟩
  · have hdouble {z : ℂ} (hz : z ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ)) :
        2 * z ∈ K := hK (mem_cyclotomicField_of_mem_twiceRotationRing ⟨z, hz, rfl⟩)
    have hqK : q ∈ K := center_mem_of_three_points hconj (zero_mem K) (hdouble hb) (hdouble hd)
      (by simpa [mul_eq_zero] using hb₀) (by simpa [mul_eq_zero] using hd₀)
      (fun he ↦ hbd (mul_left_cancel₀ (by norm_num) he))
      (by simpa [mem_sphere, dist_comm (0 : ℂ)] using hq)
      (by simpa only [mem_sphere, dist_comm (2 * b), dist_eq_norm] using hqb)
      (by simpa only [mem_sphere, dist_comm (2 * d), dist_eq_norm] using hqd)
    exact ⟨q, hqK, b, hb, hb₀, hq, hqb⟩
  have hwK : w ∈ K := hK (mem_cyclotomicField_of_mem_twiceRotationRing hwD)
  have hscaled : ((criticalRadius n / ‖w‖ : ℝ) : ℂ) ^ 2 ∈ K := by
    rw [ofReal_div, div_pow]
    exact K.div_mem hr (ofReal_norm_sq_mem hconj hwK)
  have hS : (fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ) ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact K.div_mem (hK (mem_cyclotomicField_of_mem_twiceRotationRing hz)) hwK
  obtain ⟨q, hq, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, hqa, hqb⟩ :=
    exists_two_contacts_mem_of_not_movable hconj hS hscaled hy
  obtain ⟨v, hv, heq⟩ := mem_twiceRotationRing_iff.1 ((twiceRotationRing n).sub_mem hb ha)
  have hv₀ : v ≠ 0 := by
    intro hzero
    apply hab
    rw [hzero, mul_zero, sub_eq_zero] at heq
    rw [heq]
  have hnorm (z : ℂ) (hz : dist q (z / w) = criticalRadius n / ‖w‖) :
      ‖q * w - z‖ = criticalRadius n := by
    rw [show q * w - z = (q - z / w) * w by rw [sub_mul, div_mul_cancel₀ _ hw],
      norm_mul, ← dist_eq_norm, hz, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  refine ⟨q * w - a, K.sub_mem (K.mul_mem hq hwK)
    (hK (mem_cyclotomicField_of_mem_twiceRotationRing ha)), v, hv, hv₀, hnorm a hqa, ?_⟩
  rw [← heq, sub_sub_sub_cancel_right]
  exact hnorm b hqb

/-- A finite coset cover forces two critical contacts with a center in any conjugation-closed
field containing the rotation field and the squared critical radius. -/
theorem exists_two_contacts_criticalRadius_of_finite_coset_cover_of_le {n : ℕ} (hn : n ≠ 0)
    {K : IntermediateField ℚ ℂ} (hK : cyclotomicField n ≤ K)
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) (hr : (criticalRadius n : ℂ) ^ 2 ∈ K)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ p ∈ K, ∃ a ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ),
      a ≠ 0 ∧ ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n := by
  exact exists_two_contacts_criticalRadius_of_bounded_transverse_walk_of_le
    hn hK hconj hr A H h (0 : H →+ (Fin 0 → ℝ)) 0
    (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩) hinf
    (by simpa only [AddMonoidHom.zero_apply, norm_zero, le_refl, and_true] using hcoset)
    hcenter hactive hstep

/-- When the squared critical radius lies in the rotation field, a bounded transverse cover
yields two critical contacts with a center in the rotation field. -/
theorem exists_two_contacts_criticalRadius_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (hr : (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ p ∈ cyclotomicField n, ∃ a ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ),
      a ≠ 0 ∧ ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n := by
  exact exists_two_contacts_criticalRadius_of_bounded_transverse_walk_of_le hn le_rfl
    (fun _ hz ↦ conj_mem_cyclotomicField hz) hr A H h w B hproper hinf hcoset hcenter hactive hstep

/-- When the squared critical radius lies in the rotation field, a finite coset cover yields
two critical contacts with a center in the rotation field. -/
theorem exists_two_contacts_criticalRadius_of_finite_coset_cover {n : ℕ} (hn : n ≠ 0)
    (hr : (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ p ∈ cyclotomicField n, ∃ a ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ),
      a ≠ 0 ∧ ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n := by
  exact exists_two_contacts_criticalRadius_of_finite_coset_cover_of_le hn le_rfl
    (fun _ hz ↦ conj_mem_cyclotomicField hz) hr A H h hproper hinf hcoset hcenter hactive hstep

end TDCSG.CriticalRadius
