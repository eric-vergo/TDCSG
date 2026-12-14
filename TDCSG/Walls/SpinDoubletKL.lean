/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinDoubletTen
public import TDCSG.Walls.SpinKLBasic
import all TDCSG.Walls.SpinKLSign

/-!
# Scalar compression on the moving-frame doublet

A sign probe placed before a fixed lift selects its source sites. At a
distinguished site this localizes the compression equation for *every*
lift, including the noncentral spin loops. The two-dimensional fibre
bounds the logical dimension. Equality forces all loops there to be scalar.
-/

@[expose] public noncomputable section

open Set Filter TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate lp InnerProductSpace Topology

namespace TDCSG.SpinDoublet

/-- The two coordinates use the moving-frame metric. -/
abbrev Fibre := EuclideanSpace ℂ (Fin 2)

/-- Both amplitudes on one counting-measure site register. -/
abbrev Column := ℓ²(ℂ, Fibre)

/-- The relative error entry at source site `x`. -/
def entry {n : ℕ} {r : ℝ} (G : spinLiftGroup n r) (a b : Column) (x : ℂ) : ℂ :=
  ⟪a (G.val.1 x), WithLp.toLp 2 (transport (spinLiftPhase G.val x) (b x))⟫_ℂ

variable {n : ℕ} {r : ℝ} {p : ℂ} {ι : Type*} {C : ι → Column}

/-- Exact scalar compression of every relative lifted error. The sum is over
source sites and the logical columns may have infinite support. -/
def KL (n : ℕ) (r : ℝ) (C : ι → Column) : Prop :=
  Orthonormal ℂ C ∧ ∀ G : spinLiftGroup n r, ∃ z : ℂ, ∀ i j,
    HasSum (entry G (C i) (C j)) (z * ⟪C i, C j⟫_ℂ)

/-- The full set of transported disk tests distinguishes `p` from all other sites. -/
def UniqueSite (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∀ q, p ≠ q → diskTestSignature n r p ≠ diskTestSignature n r q

open TDCSG.Physics.Holography
open TDCSG.SpinKL (probeLift probe_phase restrictBank restrictBank_insert)

variable (hn : n ≠ 0) (hr : 0 < r)

include hn hr

private theorem entry_probe (G : spinLiftGroup n r) (t : Probe n r)
    (a b : Column) (x : ℂ) :
    entry (G * probeLift hn hr t) a b x =
      spinLiftPhase (probeLift hn hr t).val x * entry G a b x := by
  have he : (probeLift hn hr t).val.1 = 1 := rfl
  unfold entry
  rw [Subgroup.coe_mul, spinLiftPhase_mul hn hr G.property (probeLift hn hr t).property,
    Prod.fst_mul, Equiv.Perm.mul_apply, he, Equiv.Perm.one_apply, probe_phase]
  split
  · rw [mul_neg_one, neg_one_mul, ← inner_neg_right]
    congr 1
    ext i
    fin_cases i <;> simp [transport, Matrix.mulVec_diagonal]
  · rw [mul_one, one_mul]

private theorem localize (hp : UniqueSite n r p) (f : spinLiftGroup n r → ℂ → ℂ)
    (hs : ∀ G, HasSum (f G) 0)
    (he : ∀ G t x, f (G * probeLift hn hr t) x =
      spinLiftPhase (probeLift hn hr t).val x * f G x)
    (G : spinLiftGroup n r) : f G p = 0 := by
  classical
  have hf (T : Finset (Probe n r)) (H : spinLiftGroup n r) :
      HasSum (restrictBank p T (f H)) 0 := by
    induction T using Finset.induction_on generalizing H with
    | empty =>
      refine (hs H).congr_fun fun x ↦ ?_
      simp [restrictBank, bank_eq_iff]
    | @insert t T _ ih =>
      let K := probeLift hn hr t
      have hv := ((ih H).add ((ih (H * K)).mul_left (spinLiftPhase K.val p))).mul_left
        (2 : ℂ)⁻¹
      rw [mul_zero, add_zero, mul_zero] at hv
      refine hv.congr_fun fun x ↦ ?_
      rw [restrictBank_insert hn hr]
      simp only [restrictBank, K, he, mul_ite, mul_zero]
  let F (T : Finset (Probe n r)) := restrictBank p T (f G)
  have hl (x : ℂ) : Tendsto (F · x) atTop (𝓝 (if x = p then f G x else 0)) := by
    apply tendsto_nhds_of_eventually_eq
    by_cases hx : x = p
    · exact Eventually.of_forall fun _ ↦ by simp [hx, F, restrictBank]
    obtain ⟨t, ht⟩ := not_forall.mp (mt Set.ext (hp x (Ne.symm hx)).symm)
    filter_upwards [eventually_ge_atTop ({t} : Finset (Probe n r))] with T hT
    have hne : bank T x ≠ bank T p :=
      fun h ↦ ht ((bank_eq_iff T x p).mp h t (hT (Finset.mem_singleton_self t)))
    simp [F, restrictBank, hne, hx]
  have hb (T : Finset (Probe n r)) (x : ℂ) : ‖F T x‖ ≤ ‖f G x‖ := by
    unfold F restrictBank
    split <;> simp
  have ht := tendsto_tsum_of_dominated_convergence (hs G).summable.norm hl
    (Eventually.of_forall hb)
  rw [tsum_ite_eq] at ht
  exact tendsto_nhds_unique ht
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall fun T ↦ (hf T G).tsum_eq))

/-- All logical entries of a single source site satisfy scalar compression for every lift. -/
theorem KL.local_entry (h : KL n r C) (hp : UniqueSite n r p) (G : spinLiftGroup n r)
    (i j k : ι) :
    entry G (C i) (C j) p = ⟪C i, C j⟫_ℂ * entry G (C k) (C k) p := by
  rw [← sub_eq_zero]
  refine localize hn hr hp
    (fun H x ↦ entry H (C i) (C j) x - ⟪C i, C j⟫_ℂ * entry H (C k) (C k) x) ?_ ?_ G
  · intro H
    obtain ⟨z, hz⟩ := h.2 H
    have hs := (hz i j).sub ((hz k k).mul_left ⟪C i, C j⟫_ℂ)
    rwa [inner_self_eq_norm_sq_to_K, h.1.1 k, RCLike.ofReal_one, one_pow, mul_one,
      mul_comm z, sub_self] at hs
  · intro H t x
    rw [entry_probe, entry_probe, mul_sub, mul_left_comm ⟪C i, C j⟫_ℂ]

omit hn hr in
private theorem entry_one (a b : Column) :
    entry (1 : spinLiftGroup n r) a b p = ⟪a p, b p⟫_ℂ := by
  unfold entry
  rw [Subgroup.coe_one, Prod.fst_one, Equiv.Perm.one_apply, spinLiftPhase_one]
  congr 1
  ext i
  fin_cases i <;> simp [transport, Matrix.mulVec_diagonal]

/-- Evaluation at any site of unique signature is a scaled isometry. -/
theorem KL.local_gram (h : KL n r C) (hp : UniqueSite n r p) (i j k : ι) :
    ⟪C i p, C j p⟫_ℂ = ⟪C i, C j⟫_ℂ * ⟪C k p, C k p⟫_ℂ := by
  simpa only [entry_one] using h.local_entry hn hr hp 1 i j k

theorem KL.independent (h : KL n r C) (hp : UniqueSite n r p) {k : ι} (hk : C k p ≠ 0) :
    LinearIndependent ℂ (fun i ↦ C i p) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i
    apply (inner_self_ne_zero (𝕜 := ℂ)).mp
    rw [h.local_gram hn hr hp i i k, inner_self_eq_norm_sq_to_K (C i), h.1.1 i,
      RCLike.ofReal_one, one_pow, one_mul]
    exact inner_self_ne_zero.mpr hk
  · intro i j hij
    rw [h.local_gram hn hr hp i j k, h.1.inner_eq_zero hij, zero_mul]

/-- One occupied distinguished site bounds even an initially infinite logical alphabet. -/
theorem KL.card_le_two (h : KL n r C) (hp : UniqueSite n r p) {k : ι} (hk : C k p ≠ 0) :
    Finite ι ∧ Nat.card ι ≤ 2 := by
  have hi := h.independent hn hr hp hk
  have := hi.finite
  let := Fintype.ofFinite ι
  refine ⟨inferInstance, ?_⟩
  simpa [Nat.card_eq_fintype_card, Fibre] using hi.fintype_card_le_finrank

omit hn hr in
private theorem scalar_of_span {v : ι → Fibre}
    (hv : Submodule.span ℂ (range v) = ⊤) (s a : ℂ)
    (h : ∀ i j, ⟪v i, WithLp.toLp 2 (transport s (v j))⟫_ℂ = a * ⟪v i, v j⟫_ℂ)
    (w : SpinFiber) : transport s w = a • w := by
  have hall (x : Fibre) : x ∈ Submodule.span ℂ (range v) := by rw [hv]; trivial
  have he (j : ι) : WithLp.toLp 2 (transport s (v j)) = a • v j := by
    let d : Fibre := WithLp.toLp 2 (transport s (v j)) - a • v j
    suffices hz : ∀ x : Fibre, ⟪x, d⟫_ℂ = 0 from
      sub_eq_zero.mp (inner_self_eq_zero.mp (hz d))
    intro x
    induction hall x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      unfold d
      rw [inner_sub_right, inner_smul_right, h, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  suffices hs : ∀ x : Fibre, transport s x = a • x.ofLp from hs (WithLp.toLp 2 w)
  intro x
  induction hall x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact congrArg WithLp.ofLp (he i)
  | zero => simp [transport]
  | add x y _ _ hx hy =>
    simp only [transport, WithLp.ofLp_add, Matrix.mulVec_add, smul_add] at *
    rw [hx, hy]
  | smul c x _ hx =>
    simp only [transport, WithLp.ofLp_smul, Matrix.mulVec_smul] at *
    rw [hx, smul_comm]

/-- In a nontrivial code, the evaluations span the fibre at an occupied distinguished
site. A loop with scalar compression therefore acts as a scalar on the entire fibre. -/
theorem KL.no_collision [Nontrivial ι] (h : KL n r C) (hp : UniqueSite n r p)
    {k : ι} (hk : C k p ≠ 0) : ¬HasFrameCollision n r p := by
  have hi := h.independent hn hr hp hk
  have := hi.finite
  let := Fintype.ofFinite ι
  have hc : Fintype.card ι = Module.finrank ℂ Fibre := by
    have hdim : Module.finrank ℂ Fibre = 2 := by simp [Fibre]
    exact le_antisymm hi.fintype_card_le_finrank (hdim.le.trans Fintype.one_lt_card)
  have hspan := hi.span_eq_top_of_card_eq_finrank hc
  apply no_collision_of_scalar hn hr (fun _ ↦ LinearEquiv.refl ℂ SpinFiber)
  intro G hG he
  let H : spinLiftGroup n r := ⟨G, hG⟩
  let a := entry H (C k) (C k) p / ⟪C k p, C k p⟫_ℂ
  refine ⟨a, scalar_of_span hspan _ _ ?_⟩
  intro i j
  have hv := h.local_entry hn hr hp H i j k
  unfold entry at hv
  rw [show H.val.1 p = p from he] at hv
  rw [h.local_gram hn hr hp i j k]
  change _ = a * _
  have he' : entry H (C k) (C k) p = a * ⟪C k p, C k p⟫_ℂ :=
    (div_mul_cancel₀ _ (inner_self_ne_zero.mpr hk)).symm
  rw [mul_left_comm, ← he']
  unfold entry
  rw [show H.val.1 p = p from he]
  exact hv

omit hn hr in
/-- No amplitude on the six exceptional orbits, even with unrestricted support
elsewhere in the plane. -/
theorem KL.regular_of_ne_zero [Nontrivial ι] (hu : overlapSuperRadius 10 10 ≤ r)
    (hr : 0 < r) (h : KL 10 r C) (hp : p ∈ activeCore 10 10 r) {k : ι} (hk : C k p ≠ 0) :
    p ∈ regular r :=
  (not_collision_iff_regular hu hp).mp
    (h.no_collision (by decide) hr (fun _ ↦ diskTestSignature_ne_ten_active hu hp) hk)

open Classical in
/-- The two coordinate kets at one site. -/
def point (p : ℂ) (i : Fin 2) : Column :=
  lp.single (E := fun _ ↦ Fibre) 2 p (EuclideanSpace.basisFun (Fin 2) ℂ i)

/-- Both polarizations of a single collision-free seed obey the error equations. -/
theorem kl_point (hp : ¬HasFrameCollision n r p) : KL n r (point p) := by
  classical
  refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, fun G ↦ ?_⟩
  · rw [point, point, lp.inner_single_left, lp.single_apply_self]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal i j
  refine ⟨if G.val.1 p = p then spinLiftPhase G.val p else 0, fun i j ↦ ?_⟩
  have hs : HasSum (entry G (point p i) (point p j))
      (entry G (point p i) (point p j) p) := by
    apply hasSum_single p
    intro q hq
    have hz : point p j q = 0 := lp.single_apply_ne (E := fun _ ↦ Fibre) 2 p _ hq
    rw [entry, hz]
    simp [transport]
  by_cases he : G.val.1 p = p
  · have hsq : spinLiftPhase G.val p ^ 2 = 1 := by
      by_contra hne
      exact hp ((hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one hn hr).mpr
        ⟨_, G.property, he, hne⟩)
    have hc : conj (spinLiftPhase G.val p) = spinLiftPhase G.val p := by
      apply mul_left_cancel₀ (norm_ne_zero_iff.mp
        (show ‖spinLiftPhase G.val p‖ ≠ 0 by rw [norm_phase hn hr G.property]; simp))
      simp [Complex.mul_conj', norm_phase hn hr G.property, ← sq, hsq]
    have ht (v : Fibre) :
        WithLp.toLp 2 (transport (spinLiftPhase G.val p) v) = spinLiftPhase G.val p • v := by
      ext k
      fin_cases k <;> simp [transport, Matrix.mulVec_diagonal, hc]
    convert hs using 1
    rw [ite_eq_left he, entry, he, ht, inner_smul_right, point, point, lp.inner_single_left,
      lp.single_apply_self, lp.single_apply_self]
  · convert hs using 1
    simp [he, entry, point]

omit hn hr in
/-- The precise sites in the closed active core admitting nonzero qubit amplitude. -/
theorem exists_qubit_iff (hu : overlapSuperRadius 10 10 ≤ r) (hr : 0 < r)
    (hp : p ∈ activeCore 10 10 r) :
    (∃ C : Fin 2 → Column, KL 10 r C ∧ C 0 p ≠ 0) ↔ p ∈ regular r := by
  constructor
  · rintro ⟨C, h, h₀⟩
    exact h.regular_of_ne_zero hu hr hp h₀
  intro h
  refine ⟨point p, kl_point (by decide) hr ((not_collision_iff_regular hu hp).mpr h), ?_⟩
  rw [point, lp.single_apply_self]
  exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero _

end TDCSG.SpinDoublet
