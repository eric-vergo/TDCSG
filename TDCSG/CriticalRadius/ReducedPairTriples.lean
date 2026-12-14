/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RestrictedCycleTranscript
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Discounted families of separately registered triples

A compact family of triples can have a different disk center for every member.
A tight triple may be taken extreme. At one extreme tuple, each state admits
at most one point mapping to it by a positive homothety of the whole state.
This reduces the simultaneous three-coordinate problem to scalar covers.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ReducedPair

open ProjectionHeight RestrictedCycle

/-- An ordered triple of planar points. Repetitions are allowed. -/
abbrev Triple := Fin 3 → ℂ

/-- Discounts act on whole tuples, with independent variation of each successor. -/
def Discounts {ι : Type*} (K : IntermediateField ℚ ℂ) (S : ι → Set Triple) : Prop :=
  ∀ i x, x ∈ extremePoints ℝ (S i) →
    ∃ (d : ℕ) (J : Fin d → ι) (a : Triple) (b : Fin d → ℝ) (y : Fin d → Triple),
      (∀ k, a k ∈ K) ∧ (∀ j, (b j : ℂ) ∈ K ∧ 0 < b j ∧ y j ∈ S (J j)) ∧
      (∑ j, b j) < 1 ∧ x = a + ∑ j, b j • y j ∧
      ∀ j, ∀ z ∈ S (J j), x + b j • (z - y j) ∈ S i

/-- A model tuple and a rigid registration for each subset of up to three tests. -/
def Registered (m n : ℕ) (M : Set Triple) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ A : Finset ℂ,
    ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard ∧
    ∀ I ⊆ A, I.card ≤ 3 → ∃ x ∈ M, ∃ f : ℂ ≃ᵢ ℂ,
      ∀ z ∈ I, ∃ j, dist (f z) (x j) ≤ ε

variable {ι : Type*} {K : IntermediateField ℚ ℂ} {S : ι → Set Triple}
  {M : Set Triple} {x : Triple} {m n : ℕ} {i : ι} {r : ℝ}

/-- Preimages of one point under all positive homotheties carrying a state into the root. -/
def sources (M : Set Triple) (x : Triple) (U : Set Triple) : Set Triple :=
  {y ∈ U | ∃ b : ℝ, 0 < b ∧ ∀ z ∈ U, x + b • (z - y) ∈ M}

/-- Two different preimages at the same state would perturb the root in opposite directions. -/
theorem sources_subsingleton (hx : x ∈ extremePoints ℝ M) (U : Set Triple) :
    (sources M x U).Subsingleton := by
  rintro y ⟨hy, a, ha, h⟩ z ⟨hz, b, hb, g⟩
  have hp : 0 < a + b := by positivity
  have eq : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have he : x + a • (z - y) = x := by
    apply hx.2 (h z hz) (g y hy)
    refine ⟨b / (a + b), a / (a + b), by positivity, by positivity, eq, ?_⟩
    rw [smul_add, smul_add, ← neg_sub z y, smul_neg, smul_neg, smul_smul, smul_smul,
      show b / (a + b) * a = a / (a + b) * b by ring]
    rw [add_add_add_comm, ← add_smul, eq, one_smul, add_neg_cancel, add_zero]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp he)).resolve_left ha.ne')).symm

private theorem extreme_source (hx : x ∈ extremePoints ℝ M) {U : Set Triple} {y : Triple}
    (hy : y ∈ sources M x U) : y ∈ extremePoints ℝ U := by
  obtain ⟨hy, t, ht, h⟩ := hy
  refine ⟨hy, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, rfl⟩
  have he := hx.2 (h u hu) (h v hv) (by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [show b = 1 - a by linarith]
    module)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp he)).resolve_left ht.ne')

/-- Even a non-exposed extreme tuple has every coordinate in the coefficient field. -/
theorem Discounts.mem [Finite ι] (h : Discounts K S) (hx : x ∈ extremePoints ℝ (S i))
    (k : Fin 3) : x k ∈ K := by
  let T (j : ι) := (fun y : Triple ↦ y k) '' sources (S i) x (S j)
  have hs (j : ι) : (T j).Subsingleton := (sources_subsingleton hx _).image _
  have hc : Cover K T := by
    intro j v w hw
    obtain ⟨u, hu, rfl⟩ := hw.1
    obtain ⟨d, J, a, b, y, ha, hb, hd, he, hm⟩ := h j u (extreme_source hx hu)
    obtain ⟨_, t, ht, hg⟩ := hu
    have hy (l : Fin d) : y l k ∈ T (J l) := by
      refine ⟨y l, ⟨(hb l).2.2, t * b l, mul_pos ht (hb l).2.1, ?_⟩, rfl⟩
      intro z hz
      simpa only [add_sub_cancel_left, smul_smul] using hg _ (hm l z hz)
    refine ⟨d, J, a k, b, fun l ↦ y l k, ha k, fun l ↦ ⟨(hb l).1, (hb l).2.1, hy l⟩,
      hd, ?_, ?_⟩
    · simpa [Finset.sum_apply] using congrFun he k
    · intro l z hz
      rw [hs _ hz (hy l), sub_self, smul_zero, add_zero]
      exact hw.1
  apply hc.mem_of_exposes (i := i) (v := 0)
  refine ⟨⟨x, ⟨hx.1, 1, zero_lt_one, ?_⟩, rfl⟩, fun z hz _ ↦ hs _ hz ?_⟩
  · intro z hz
    simpa using hz
  · exact ⟨x, ⟨hx.1, 1, zero_lt_one, fun z hz ↦ by simpa using hz⟩, rfl⟩

/-- A uniform budget for a family of triples. Centers may vary arbitrarily. -/
def Fits (M : Set Triple) (r : ℝ) : Prop := ∀ x ∈ M, ∃ p, range x ⊆ closedBall p r

/-- Uniform budgets bound the first threshold even under independent registrations. -/
theorem Registered.first_le (h : Registered m n M) (had : Admissible m n)
    (hs : Fits M r) : firstRadius m n ≤ r := by
  rw [firstRadius_eq_iSup_threshold had]
  apply ciSup_le
  intro k
  by_contra! he
  let ε := (threshold m n k - r) / 2
  obtain ⟨A, hf, ht⟩ := h k ε (by unfold ε; linarith)
  have hthree (I : Finset ℂ) (hi : I ⊆ A) (hc : I.card ≤ Module.finrank ℝ ℂ + 1) :
      (⋂ z ∈ I, closedBall z (r + ε)).Nonempty := by
    obtain ⟨x, hx, f, hfit⟩ := ht I hi (by simpa only [finrank_real_complex] using hc)
    obtain ⟨p, hp⟩ := hs x hx
    refine ⟨f.symm p, mem_iInter₂.mpr fun z hz ↦ ?_⟩
    obtain ⟨j, hj⟩ := hfit z hz
    rw [mem_closedBall, ← f.dist_eq, f.apply_symm_apply, dist_comm, add_comm]
    exact (dist_triangle _ (x j) _).trans (add_le_add hj (mem_closedBall.mp (hp ⟨j, rfl⟩)))
  obtain ⟨q, hq⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := A)
    (F := fun x ↦ closedBall x (r + ε)) (fun _ _ ↦ convex_closedBall _ _) hthree
  have hsub : (A : Set ℂ) ⊆ closedBall q (r + ε) :=
    fun x hx ↦ mem_closedBall_comm.mp (mem_iInter₂.mp hq x hx)
  have hl : threshold m n k ≤ r + ε := (isLeast_threshold had k).2
    ⟨q, hf.trans (encard_le_encard (frames_mono hsub))⟩
  unfold ε at hl
  linarith only [hl, he]

private def diagonal : Set Triple := range fun p : ℂ ↦ fun _ ↦ p

private theorem tight_extreme (hs : Fits M r) :
    IsExtreme ℝ M (M ∩ {x | r ≤ infDist x diagonal}) := by
  refine ⟨inter_subset_left, ?_⟩
  rintro y hy z hz _ ⟨_, ht⟩ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hy, ?_⟩
  change r ≤ infDist y diagonal
  by_contra! h
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (infDist_lt_iff (show diagonal.Nonempty from
    ⟨_, 0, rfl⟩)).mp h
  obtain ⟨q, hq⟩ := hs z hz
  have hr := dist_nonneg.trans hp.le
  have hq' : dist z (fun _ ↦ q) ≤ r :=
    (dist_pi_le_iff hr).mpr fun j ↦ mem_closedBall.mp (hq ⟨j, rfl⟩)
  have hf : a • (fun _ : Fin 3 ↦ p) + b • (fun _ : Fin 3 ↦ q) ∈ diagonal :=
    ⟨a • p + b • q, rfl⟩
  have he := le_trans (show r ≤ infDist (a • y + b • z) diagonal from ht)
    (infDist_le_dist_of_mem hf)
  rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub] at he
  have hl := he.trans (norm_add_le _ _)
  rw [norm_smul_of_nonneg ha.le, norm_smul_of_nonneg hb.le,
    ← dist_eq_norm, ← dist_eq_norm] at hl
  have hd := hl.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha)
    (mul_le_mul_of_nonneg_left hq' hb.le))
  rw [← add_mul, hab, one_mul] at hd
  exact lt_irrefl _ hd

/-- The compact model contains an extreme triple attaining the full threshold. -/
theorem Registered.extreme (h : Registered m n M) (had : Admissible m n) (hc : IsCompact M)
    (hs : Fits M (firstRadius m n)) :
    ∃ x ∈ extremePoints ℝ M,
      IsLeast {t : ℝ | ∃ p, range x ⊆ closedBall p t} (firstRadius m n) := by
  let r := firstRadius m n
  have hn : M.Nonempty := by
    obtain ⟨A, _, ht⟩ := h 0 1 one_pos
    obtain ⟨x, hx, _⟩ := ht ∅ (Finset.empty_subset A) (by simp)
    exact ⟨x, hx⟩
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hn (continuous_infDist_pt diagonal).continuousOn
  have hle : r ≤ infDist y diagonal := by
    by_contra! he
    obtain ⟨t, ht, htr⟩ := exists_between he
    apply htr.not_ge
    apply h.first_le had
    intro z hz
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (infDist_lt_iff (show diagonal.Nonempty from
      ⟨_, 0, rfl⟩)).mp ((hmax hz).trans_lt ht)
    exact ⟨p, by rintro _ ⟨j, rfl⟩; exact (dist_le_pi_dist _ _ j).trans hp.le⟩
  have ht : IsCompact (M ∩ {z | r ≤ infDist z diagonal}) :=
    hc.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  obtain ⟨x, hx⟩ := ht.extremePoints_nonempty ⟨y, hy, hle⟩
  refine ⟨x, (tight_extreme hs).extremePoints_subset_extremePoints hx,
    hs x hx.1.1, ?_⟩
  rintro t ⟨p, hp⟩
  have hn' := dist_nonneg.trans (mem_closedBall.mp (hp ⟨0, rfl⟩))
  have hb : dist x (fun _ ↦ p) ≤ t :=
    (dist_pi_le_iff hn').mpr fun j ↦ mem_closedBall.mp (hp ⟨j, rfl⟩)
  exact le_trans hx.1.2 ((infDist_le_dist_of_mem (show (fun _ ↦ p) ∈ diagonal from
    ⟨p, rfl⟩)).trans hb)

/-- A discounted model in the common rotation field forces the squared mixed first
radius into that field. No common registration, center or distinguished triple is assumed. -/
theorem Discounts.first_sq_mem [Finite ι] (h : Discounts (cyclotomicField (m.lcm n)) S)
    (had : Admissible m n) (hc : IsCompact (S i)) (ht : Registered m n (S i))
    (hs : Fits (S i) (firstRadius m n)) :
    (firstRadius m n : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨x, hx, hl⟩ := ht.extreme had hc hs
  obtain ⟨p, hp⟩ := hl.1
  have hf : range x ⊆ cyclotomicField (m.lcm n) := by
    rintro _ ⟨j, rfl⟩
    exact h.mem hx j
  obtain ⟨a, ⟨ha, hb⟩, hf'⟩ :=
    exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
      (finite_range x).isCompact hp hf hl
  have hd := sub_mem (hf ha) hf'
  rw [← mem_sphere.mp hb, dist_eq_norm, ← Complex.mul_conj']
  exact mul_mem hd (conj_mem_cyclotomicField hd)

end TDCSG.CriticalRadius.ReducedPair

end
