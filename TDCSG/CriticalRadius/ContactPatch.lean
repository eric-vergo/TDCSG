/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ShiftLines
import TDCSG.CriticalRadius.MinimalAvoidance

/-!
# Local collinearity from disk contacts

A bounded number of strict moves takes every infinite strict orbit in a line-covered
minimal set to a relatively open segment patch. Closed preimages of a compact part
of the patch then cover the entire minimal set. Near any point, a second seed can
follow the same moves strictly if it lies inside each contacting disk containing
the first seed. The two seeds and the point are therefore collinear.
-/

public section

open Complex Filter Metric Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K E F U : Set ℂ} {p q z y w c : ℂ}

private def ContactImplication (r : ℝ) (z y w : ℂ) : Prop :=
  ∀ c : ℂ, IsAlgebraic ℚ c → dist z c = r → dist y c ≤ r → dist w c < r

private theorem ContactImplication.rotate (h : ContactImplication r z y w)
    (hn : n ≠ 0) (hc : IsAlgebraic ℚ c) :
    ContactImplication r (rotation n c z) (rotation n c y) (rotation n c w) := by
  let u := exp (-(2 * π * I / n))
  let b := c - u * c
  have hu : IsAlgebraic ℚ u := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  have hb : IsAlgebraic ℚ b := hc.sub (hu.mul hc)
  intro d hd
  have he (x : ℂ) : dist (rotation n c x) d = dist x ((d - b) / u) := by
    rw [← dist_affine_eq_dist_pullback (show ‖u‖ = 1 from norm_exp_rotationAngle n)]
    congr 1
    unfold rotation b u
    ring
  rw [he, he, he]
  apply h
  rw [div_eq_mul_inv]
  exact (hd.sub hb).mul hu.inv

private theorem eventually_strict_of_contact (hc : IsAlgebraic ℚ c) (z : ℂ) :
    ∀ᶠ x in 𝓝 (z, z), x.1 ∈ closedBall c r → ContactImplication r z x.1 x.2 →
      x.2 ∈ ball c r := by
  rcases lt_trichotomy (dist z c) r with h | h | h
  · filter_upwards [(isOpen_ball.preimage continuous_snd).eventually_mem
      (show (z, z) ∈ Prod.snd ⁻¹' ball c r from h)] with x hx
    exact fun _ _ ↦ hx
  · exact Eventually.of_forall fun _ hx h' ↦ h' c hc h hx
  · filter_upwards [(isClosed_closedBall.isOpen_compl.preimage continuous_fst).eventually_mem
      (show (z, z) ∈ Prod.fst ⁻¹' (closedBall c r)ᶜ from h.not_ge)] with x hx
    exact fun hy _ ↦ (hx hy).elim

private theorem determinant_rotation_sub (n : ℕ) (c y w z : ℂ) :
    determinant (rotation n c y - rotation n c z) (rotation n c w - rotation n c z) =
      determinant (y - z) (w - z) := by
  have he (u a b : ℂ) : determinant (u * a) (u * b) = normSq u * determinant a b := by
    simp only [determinant, normSq_apply, mul_re, mul_im]
    ring
  simp only [rotation, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, he,
    normSq_eq_norm_sq, norm_exp_rotationAngle, one_pow, one_mul]

private theorem determinant_sub_eq_zero_of_mem_segment
    (hy : y ∈ segment ℝ p q) (hw : w ∈ segment ℝ p q) (hz : z ∈ segment ℝ p q) :
    determinant (y - z) (w - z) = 0 := by
  rw [segment_eq_image'] at hy hw hz
  obtain ⟨a, -, rfl⟩ := hy
  obtain ⟨b, -, rfl⟩ := hw
  obtain ⟨d, -, rfl⟩ := hz
  simp only [add_sub_add_left_eq_sub, determinant, sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- The closed set of first seeds need not lie in the minimal set. Only the second
seed must remain there as we transport both points toward the segment patch. -/
private def ContactPatch (r : ℝ) (K E : Set ℂ) : Prop :=
  IsClosed E ∧ ∀ z : ℂ, ∀ᶠ x in 𝓝 (z, z),
    x.1 ∈ E → x.2 ∈ K → ContactImplication r z x.1 x.2 → determinant (x.1 - z) (x.2 - z) = 0

private theorem contactPatch_of_segment (hE : IsClosed E) (hsub : E ⊆ K ∩ U)
    (hU : IsOpen U) (hseg : K ∩ U ⊆ segment ℝ p q) : ContactPatch r K E := by
  refine ⟨hE, fun z ↦ ?_⟩
  by_cases hz : z ∈ E
  · filter_upwards [(hU.preimage continuous_snd).eventually_mem
      (show (z, z) ∈ Prod.snd ⁻¹' U from (hsub hz).2)] with x hx
    exact fun hy hw _ ↦ determinant_sub_eq_zero_of_mem_segment
      (hseg (hsub hy)) (hseg ⟨hw, hx⟩) (hseg (hsub hz))
  · filter_upwards [(hE.isOpen_compl.preimage continuous_fst).eventually_mem
      (show (z, z) ∈ Prod.fst ⁻¹' Eᶜ from hz)] with x hx
    exact fun hy _ _ ↦ (hx hy).elim

private theorem ContactPatch.union (hE : ContactPatch r K E) (hF : ContactPatch r K F) :
    ContactPatch r K (E ∪ F) := by
  refine ⟨hE.1.union hF.1, fun z ↦ ?_⟩
  filter_upwards [hE.2 z, hF.2 z] with x he hf
  exact fun hx ↦ hx.elim he hf

private theorem ContactPatch.preimage (hE : ContactPatch r K E) (hK : IsMinimalStrictSet n r K)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    ContactPatch r K (closedBall c r ∩ rotation n c ⁻¹' E) := by
  have hcont : Continuous (rotation n c) := by unfold rotation; fun_prop
  refine ⟨isClosed_closedBall.inter (hE.1.preimage hcont), fun z ↦ ?_⟩
  have hmap : Continuous (fun x : ℂ × ℂ ↦ (rotation n c x.1, rotation n c x.2)) :=
    (hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd)
  have hca := isAlgebraic_of_mem_centers hc
  filter_upwards [hmap.continuousAt.eventually (hE.2 (rotation n c z)),
    eventually_strict_of_contact (r := r) hca z] with x he hstrict
  intro hy hw h
  have hw' := hK.invariant _ hw (rotation_mem_strictOrbit_of_mem_ball hc (hstrict hy.1 h))
  rw [← determinant_rotation_sub n c]
  exact he hy.2 hw' (h.rotate hK.order_ne_zero hca)

private theorem ContactPatch.exists_cover (hE : ContactPatch r K E)
    (hK : IsMinimalStrictSet n r K) (j : ℕ) :
    ∃ F, ContactPatch r K F ∧ ∀ x : ℂ, ∀ y ∈ orbitWordBall n r j x, y ∈ E → x ∈ F := by
  induction j generalizing E with
  | zero =>
    refine ⟨E, hE, fun x y hy hyE ↦ ?_⟩
    exact (Finset.mem_singleton.mp hy : y = x) ▸ hyE
  | succ j ih =>
    have hpre := (hE.union (hE.preimage hK (c := leftCenter) (by simp))).union
      (hE.preimage hK (c := rightCenter) (by simp))
    obtain ⟨F, hF, hcover⟩ := ih hpre
    refine ⟨F, hF, fun x y hy hyE ↦ ?_⟩
    rcases mem_orbitWordBall_succ_iff.mp hy with hy | ⟨z, hz, c, hc, hzc, rfl⟩
    · exact hcover x y hy (.inl (.inl hyE))
    apply hcover x z hz
    rcases hc with rfl | rfl
    · exact .inl (.inr ⟨hzc, hyE⟩)
    · exact .inr ⟨hzc, hyE⟩

/-- Near any point, two seeds of a minimal set covered by lines are collinear with
that point whenever the second lies strictly inside every disk of algebraic center
and radius `r` that contains the first and has the point on its boundary. -/
theorem IsMinimalStrictSet.exists_pos_collinear_of_contact_implication
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) (z : ℂ) :
    ∃ ε > (0 : ℝ), ∀ y ∈ K, ∀ w ∈ K, dist y z < ε → dist w z < ε →
      (∀ c : ℂ, IsAlgebraic ℚ c → dist z c = r → dist y c ≤ r → dist w c < r) →
      determinant (y - z) (w - z) = 0 := by
  obtain ⟨p, q, -, -, U, hU, ⟨a, ha, haU⟩, hseg⟩ :=
    hK.exists_segment_patch_of_coveredByLines hline
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds haU)
  have hE : ContactPatch r K (K ∩ closedBall a δ) := contactPatch_of_segment
    (hK.compact.isClosed.inter isClosed_closedBall) (inter_subset_inter_right _ hball) hU hseg
  obtain ⟨j, hj⟩ := hK.exists_strictWordHits_of_infinite isOpen_ball
    (show (K ∩ ball a δ).Nonempty from ⟨a, ha, mem_ball_self hδ⟩)
  obtain ⟨F, hF, hcover⟩ := hE.exists_cover hK j
  obtain ⟨b, hb, hinf⟩ := hK.exists_infinite
  have hsub : K ⊆ F := by
    rw [← hK.dense b hb hinf]
    apply closure_minimal _ hF.1
    intro x hx
    have hxK := hK.invariant b hb hx
    obtain ⟨s, hs, y, hy, hya⟩ := hj x hxK ((strictOrbit_eq_of_mem hx).symm ▸ hinf)
    have hyK := hK.invariant x hxK ⟨s, hs, orbitWordBall_subset_orbit n s j x hy⟩
    exact hcover x y (orbitWordBall_mono_radius hs.le hy) ⟨hyK, ball_subset_closedBall hya⟩
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hF.2 z)
  refine ⟨ε, hε, fun y hy w hw hyz hwz ↦ he (y := (y, w)) ?_ (hsub hy) hw⟩
  rw [Prod.dist_eq]
  exact max_lt hyz hwz

end TDCSG.CriticalRadius

end
