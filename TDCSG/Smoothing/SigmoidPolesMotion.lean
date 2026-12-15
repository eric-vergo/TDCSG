/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SigmoidPolesAnalytic
public import TDCSG.Smoothing.Profiles
public import TDCSG.Smoothing.TupleTorusMotion

/-!
# Angular motion from local identities

A Baire argument turns the relations valid on neighborhoods into continuous
motions at every parameter, even where additional resonances occur.
-/

@[expose] public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.Smoothing.SigmoidPoles

noncomputable section

variable {ι : Type*} {K : Set (ι → ℂ)} {g : ℝ → ℝ} {c : ℂ}
    {X : Type*} [TopologicalSpace X] [BaireSpace X]

private theorem displace [Fintype ι] (hK : IsClosed K) (hT : MapsTo (fun y i ↦ twist c g (y i)) K K)
    {z : ι → ℂ} (hz : z ∈ K) (v : ι → ℝ)
    (hv : ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * g ‖z i - c‖ = m) →
      ∑ i, (k i : ℝ) * v i = 0) (t : ℝ) :
    (fun i ↦ c + phase (t * v i) * (z i - c)) ∈ K := by
  have h : closure (range (fun (n : ℕ) i ↦ (twist c g)^[n] (z i))) ⊆ K := by
    refine closure_minimal (range_subset_iff.mpr fun n ↦ ?_) hK
    induction n with
    | zero => exact hz
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hT ih
  apply h
  rw [closure_range_iterate_twist]
  refine ⟨fun i ↦ ((t * v i : ℝ) : AddCircle (1 : ℝ)), fun k hk ↦ ?_, ?_⟩
  · exact (UnitAddTorus.mem_closure_range_nsmul_iff _ _).mp
      (smul_coe_real_mem_closure_range_nsmul _ v hv t) k
      ((mFourier_coe_real_eq_one_iff _ _).mpr hk)
  · funext i
    simp [rotation, AddCircle.toCircle_apply_mk, phase]

/-- If every local equality to one of countably many levels requires a
property of its index, all equalities have that property on a dense set. -/
theorem dense_of_local_relations {α β : Type*} [Countable α] [Countable β]
    (F : α → X → ℝ) (b : β → ℝ) (P : α → Prop) (hc : ∀ k, Continuous (F k))
    (hP : ∀ x k m, (∀ᶠ y in 𝓝 x, F k y = b m) → P k) :
    Dense {x | ∀ k m, F k x = b m → P k} := by
  let U (p : α × β) := {y | F p.1 y = b p.2 → P p.1}
  have hopen (p) : IsOpen (U p) := by
    by_cases h : P p.1
    · simp [U, h]
    · simp only [U, h, imp_false]
      exact isOpen_ne_fun (hc _) continuous_const
  have hd : Dense (⋂ p, U p) := by
    refine dense_iInter_of_isOpen hopen fun p ↦ dense_iff_inter_open.mpr ?_
    rintro W hW ⟨y, hy⟩
    by_contra hn
    have he : ∀ᶠ w in 𝓝 y, F p.1 w = b p.2 := by
      filter_upwards [hW.mem_nhds hy] with w hw
      exact by_contra fun h ↦ hn ⟨w, hw, fun e ↦ (h e).elim⟩
    exact hn ⟨y, hy, fun _ ↦ hP y p.1 p.2 he⟩
  exact hd.mono fun _ hy k m ↦ mem_iInter.mp hy (k, m)

/-- A phase direction annihilating every local integer identity on the
parameter space is available at every parameter of the family. -/
theorem displace_of_local [Fintype ι] (hK : IsClosed K)
    (hT : MapsTo (fun y i ↦ twist c g (y i)) K K)
    (hg : Continuous g) {z : X → ι → ℂ} (hc : Continuous z) (hz : ∀ x, z x ∈ K) (v : ι → ℝ)
    (hv : ∀ (x : X) (k : ι → ℤ) (m : ℤ),
      (∀ᶠ y in 𝓝 x, ∑ i, (k i : ℝ) * g ‖z y i - c‖ = m) →
        ∑ i, (k i : ℝ) * v i = 0) (x : X) (t : ℝ) :
    (fun i ↦ c + phase (t * v i) * (z x i - c)) ∈ K := by
  let F (k : ι → ℤ) (y : X) := ∑ i, (k i : ℝ) * g ‖z y i - c‖
  have hd := dense_of_local_relations F Int.cast (fun k ↦ ∑ i, (k i : ℝ) * v i = 0)
    (fun _ ↦ by unfold F; fun_prop) hv
  let D (y : X) (i : ι) := c + phase (t * v i) * (z y i - c)
  have hD : Continuous D := continuous_pi fun i ↦ continuous_const.add
    (continuous_const.mul (((continuous_apply i).comp hc).sub continuous_const))
  refine closure_minimal (t := D ⁻¹' K) ?_ (hK.preimage hD) (hd x)
  intro y hy
  exact displace hK hT (hz y) v (fun k ⟨m, hm⟩ ↦ hy k m hm) t

/-- Common left angles in a closed invariant set. -/
theorem common_left [Finite ι] (hK : IsClosed K) (hT : MapsTo (fun y i ↦ twist 0 g (y i)) K K)
    {z : ι → ℂ} {r : ℝ} (hz : z ∈ K) (hr : ∀ i, ‖z i‖ = r) (hi : Irrational (g r))
    (u : Circle) : (fun i ↦ (u : ℂ) * z i) ∈ K := by
  let := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := exists_phase_eq u
  have hv (k : ι → ℤ) (hk : ∃ m : ℤ, ∑ i, (k i : ℝ) * g ‖z i - 0‖ = m) :
      ∑ i, (k i : ℝ) * 1 = 0 := by
    obtain ⟨m, hm⟩ := hk
    simp only [sub_zero, hr, ← Finset.sum_mul, ← Int.cast_sum] at hm
    have he : ∑ i, k i = 0 := by
      by_contra hne
      exact (hi.intCast_mul hne).ne_int m hm
    simp [← Int.cast_sum, he]
  simpa [ht] using displace hK hT hz (fun _ ↦ 1) hv t

variable [DecidableEq ι]

/-- A common left rotation on a chosen set of coordinates, in radians. -/
def swing (s : Finset ι) (z : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  if i ∈ s then exp (t * I) * z i else z i

theorem continuous_swing (s : Finset ι) (z : ι → ℂ) : Continuous (swing s z) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ s <;> simp only [swing, h, ite_true, ite_false] <;> fun_prop

@[simp] theorem swing_zero (s : Finset ι) (z : ι → ℂ) : swing s z 0 = z := by
  funext i
  simp [swing]

/-- A block with the same varying left radius can rotate together while
all remaining points stay fixed. -/
theorem swing_of_varying_radius [Finite ι] (hK : IsClosed K)
    (hT : MapsTo (fun y i ↦ twist 0 g (y i)) K K) (hg : Continuous g)
    {z : X → ι → ℂ} (hc : Continuous z) (hz : ∀ x, z x ∈ K)
    (s : Finset ι) (ρ : X → ℝ) (hr : ∀ x i, i ∈ s → ‖z x i‖ = ρ x)
    (hfix : ∀ x y i, i ∉ s → z x i = z y i)
    (hvar : ∀ x, ¬∀ᶠ y in 𝓝 x, g (ρ y) = g (ρ x)) (x : X) (t : ℝ) :
    swing s (z x) t ∈ K := by
  let := Fintype.ofFinite ι
  let v : ι → ℝ := fun i ↦ if i ∈ s then 1 else 0
  have hv (u : X) (k : ι → ℤ) (m : ℤ)
      (hm : ∀ᶠ y in 𝓝 u, ∑ i, (k i : ℝ) * g ‖z y i - 0‖ = m) :
      ∑ i, (k i : ℝ) * v i = 0 := by
    simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    by_contra hn
    apply hvar u
    filter_upwards [hm] with y hy
    have he := hy.trans hm.self_of_nhds.symm
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hn
    rw [mul_zero, Finset.sum_mul, ← he]
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (f := fun i ↦ (k i : ℝ) * g ‖z y i - 0‖ - (k i : ℝ) * g ‖z u i - 0‖)
      (fun i _ hi ↦ by rw [hfix y u i hi, sub_self])]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hr _ i hi, mul_sub]
  have h := displace_of_local hK hT hg hc hz v hv x (t / (2 * π))
  convert h using 1
  funext i
  by_cases hi : i ∈ s
  · simp only [swing, hi, ite_true, v, mul_one, phase, sub_zero, zero_add, Circle.coe_exp,
      mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  · simp [swing, v, hi]

end

end TDCSG.Smoothing.SigmoidPoles
