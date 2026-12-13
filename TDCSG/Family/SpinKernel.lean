/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FiniteTests
public import TDCSG.Family.SpinLift

/-!
# Phases of lifted disk rotations

In the fibre coordinates given by the affine frame, a lifted word acts by a phase and its
conjugate. A finite set of disk tests determines the phase and the affine formula of the
plane action at a given point. For a lift fixing the plane, a phase whose square differs
from one can therefore occur only at a finitely isolated point.
-/

@[expose] public section

open Complex Equiv Matrix Metric Set
open scoped ComplexConjugate

namespace TDCSG.Family

/-- The phase of a lifted permutation at a point, read from the first frame vector. -/
def spinLiftPhase (G : Perm ℂ × Perm SpinBundle) (z : ℂ) : ℂ :=
  (G.2 (z, ![1, 0])).2 0

private structure LiftForm (n : ℕ) (r : ℝ) (G : Perm ℂ × Perm SpinBundle) (s : ℂ → ℂ) :
    Prop where
  pow_eq_one : ∀ z, s z ^ (2 * n) = 1
  apply_frame : ∀ (z : ℂ) (v : SpinFiber), G.2 (z, affineFrame z *ᵥ v) =
    (G.1 z, affineFrame (G.1 z) *ᵥ (diagonal ![s z, conj (s z)] *ᵥ v))
  local_affine : ∀ z, ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
    ∀ y, (∀ t ∈ T, t ∈ diskTestSignature n r z ↔ t ∈ diskTestSignature n r y) →
      s y = s z ∧ G.1 y = G.1 z + s z ^ 2 * (y - z)

private theorem phaseDiagonal_one :
    diagonal ![(1 : ℂ), conj 1] = 1 := by
  rw [map_one, diagonal_vec2, one_fin_two]

private theorem phaseDiagonal_neg_one :
    diagonal ![(-1 : ℂ), conj (-1)] = -1 := by
  rw [map_neg, map_one, diagonal_vec2, one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem phaseDiagonal_mulVec (s t : ℂ) (v : SpinFiber) :
    diagonal ![s, conj s] *ᵥ (diagonal ![t, conj t] *ᵥ v) =
      diagonal ![s * t, conj (s * t)] *ᵥ v := by
  rw [mulVec_mulVec, diagonal_mul_diagonal]
  congr 2
  funext i
  fin_cases i <;> simp [map_mul]

private theorem affineFrame_mulVec_first (z s : ℂ) :
    affineFrame z *ᵥ ![s, 0] = ![s, 0] := by
  funext i
  fin_cases i <;> simp [affineFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem phaseDiagonal_mulVec_first (s : ℂ) :
    diagonal ![s, conj s] *ᵥ ![1, 0] = ![s, 0] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

private theorem affineFrame_mulVec_surjective (z : ℂ) :
    Function.Surjective (fun v : SpinFiber ↦ affineFrame z *ᵥ v) := by
  have h : affineFrame z * affineFrame (-z) = 1 := by
    simp [affineFrame, one_fin_two]
  intro v
  refine ⟨affineFrame (-z) *ᵥ v, ?_⟩
  change affineFrame z *ᵥ (affineFrame (-z) *ᵥ v) = v
  rw [mulVec_mulVec, h, one_mulVec]

private theorem spinLift_fst_mem {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) : G.1 ∈ GG n n r r := by
  have h := Subgroup.mem_map_of_mem (MonoidHom.fst (Perm ℂ) (Perm SpinBundle)) hG
  rwa [map_spinLiftGroup_fst n hr] at h

private noncomputable def precomposeDiskTest {n : ℕ} {r : ℝ} (g : GG n n r r)
    (t : GG n n r r × ({leftCenter, rightCenter} : Set ℂ)) :
    GG n n r r × ({leftCenter, rightCenter} : Set ℂ) :=
  (t.1 * g, t.2)

private theorem liftForm_generator {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    LiftForm n r (spinLiftGenerator n r c) (spinGatePhase c (encode n r)) := by
  classical
  let w := encode n r
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ closedBall c (‖w‖ ^ 2)
    · have hz' : z ∈ closedBall c r := by rwa [norm_encode_sq n hr.le] at hz
      have h := spinMatrix_encode_pow_double hn hr hz'
      rw [spinMatrix_of_mem hz, spinPhaseMatrix_pow] at h
      have hphase := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
      simpa [spinGatePhase, hz, w, spinPhaseMatrix, one_fin_two] using hphase
    · simp [spinGatePhase, w, hz]
  · intro z v
    simp only [spinLiftGenerator, spinBundlePerm_apply, mulVec_mulVec, spinMatrix_mul_affineFrame]
  · intro z
    let a : GG n n r r × ({leftCenter, rightCenter} : Set ℂ) := (1, ⟨c, hc⟩)
    refine ⟨{a}, fun y hy ↦ ?_⟩
    have hball := hy a (Finset.mem_singleton_self a)
    change z ∈ closedBall c r ↔ y ∈ closedBall c r at hball
    have hphase : spinGatePhase c w y = spinGatePhase c w z := by
      simp only [spinGatePhase, w, norm_encode_sq n hr.le]
      exact if_congr hball.symm rfl rfl
    have hbase (x : ℂ) : spinPerm c w x = c + spinGatePhase c w x ^ 2 * (x - c) := by
      simp only [spinPerm_apply, spinGatePhase]
      split_ifs <;> simp
    refine ⟨hphase, ?_⟩
    change spinPerm c w y = spinPerm c w z + spinGatePhase c w z ^ 2 * (y - z)
    rw [hbase y, hbase z, hphase]
    ring

private theorem liftForm_one (n : ℕ) (r : ℝ) : LiftForm n r 1 (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pow _, ?_, ?_⟩
  · intro z v
    change (z, affineFrame z *ᵥ v) =
      (z, affineFrame z *ᵥ (diagonal ![(1 : ℂ), conj 1] *ᵥ v))
    rw [phaseDiagonal_one, one_mulVec]
  · intro z
    exact ⟨∅, fun y _ ↦ ⟨rfl, by simp⟩⟩

private theorem LiftForm.mul {n : ℕ} {r : ℝ} {G H : Perm ℂ × Perm SpinBundle}
    {s t : ℂ → ℂ} (hs : LiftForm n r G s) (ht : LiftForm n r H t) (hH : H.1 ∈ GG n n r r) :
    LiftForm n r (G * H) (fun z ↦ s (H.1 z) * t z) := by
  classical
  refine ⟨fun z ↦ by rw [mul_pow, hs.pow_eq_one, ht.pow_eq_one, one_mul], ?_, ?_⟩
  · intro z v
    simp only [Prod.snd_mul, Prod.fst_mul, Perm.mul_apply, ht.apply_frame, hs.apply_frame,
      phaseDiagonal_mulVec]
  · intro z
    let g : GG n n r r := ⟨H.1, hH⟩
    obtain ⟨Ts, hs'⟩ := hs.local_affine (H.1 z)
    obtain ⟨Tt, ht'⟩ := ht.local_affine z
    refine ⟨Tt ∪ Ts.image (precomposeDiskTest g), fun y hy ↦ ?_⟩
    obtain ⟨htphase, htbase⟩ := ht' y fun a ha ↦ hy a (Finset.mem_union_left _ ha)
    obtain ⟨hsphase, hsbase⟩ := hs' (H.1 y) fun a ha ↦
      hy (precomposeDiskTest g a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
    refine ⟨by simp only [hsphase, htphase], ?_⟩
    change G.1 (H.1 y) = G.1 (H.1 z) + (s (H.1 z) * t z) ^ 2 * (y - z)
    rw [hsbase, htbase]
    ring

private theorem LiftForm.inv {n : ℕ} (hn : n ≠ 0) {r : ℝ} {G : Perm ℂ × Perm SpinBundle}
    {s : ℂ → ℂ} (hs : LiftForm n r G s) (hG : G.1 ∈ GG n n r r) :
    LiftForm n r G⁻¹ (fun z ↦ (s (G.1.symm z))⁻¹) := by
  classical
  have hne (x : ℂ) : s x ≠ 0 := by
    intro hx
    have hp := hs.pow_eq_one x
    rw [hx, zero_pow (Nat.mul_ne_zero two_ne_zero hn)] at hp
    exact zero_ne_one hp
  refine ⟨fun z ↦ by rw [inv_pow, hs.pow_eq_one, inv_one], ?_, ?_⟩
  · intro z v
    change G.2.symm (z, affineFrame z *ᵥ v) =
      (G.1.symm z, affineFrame (G.1.symm z) *ᵥ
        (diagonal ![(s (G.1.symm z))⁻¹, conj ((s (G.1.symm z))⁻¹)] *ᵥ v))
    apply G.2.symm_apply_eq.mpr
    rw [hs.apply_frame, G.1.apply_symm_apply, phaseDiagonal_mulVec, mul_inv_cancel₀ (hne _),
      phaseDiagonal_one, one_mulVec]
  · intro z
    let g : GG n n r r := ⟨G.1⁻¹, (GG n n r r).inv_mem hG⟩
    obtain ⟨T, hT⟩ := hs.local_affine (G.1.symm z)
    refine ⟨T.image (precomposeDiskTest g), fun y hy ↦ ?_⟩
    obtain ⟨hphase, hbase⟩ := hT (G.1.symm y) fun a ha ↦
      hy (precomposeDiskTest g a) (Finset.mem_image_of_mem _ ha)
    refine ⟨congrArg Inv.inv hphase, ?_⟩
    simp only [Equiv.apply_symm_apply] at hbase
    have hdiff : s (G.1.symm z) ^ 2 * (G.1.symm y - G.1.symm z) = y - z := by
      linear_combination -hbase
    change G.1.symm y = G.1.symm z + (s (G.1.symm z))⁻¹ ^ 2 * (y - z)
    rw [← hdiff, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hne _)), one_mul]
    ring

private theorem exists_spinLift_form {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) :
    ∃ s : ℂ → ℂ, LiftForm n r G s := by
  refine Subgroup.closure_induction (p := fun f _ ↦ ∃ s, LiftForm n r f s)
    ?_ ?_ ?_ ?_ hG
  · intro f hf
    rcases hf with rfl | rfl
    · exact ⟨_, liftForm_generator hn hr (c := leftCenter) (by simp)⟩
    · exact ⟨_, liftForm_generator hn hr (c := rightCenter) (by simp)⟩
  · exact ⟨_, liftForm_one n r⟩
  · rintro f g _ hg ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨_, hs.mul ht (spinLift_fst_mem hr.le hg)⟩
  · rintro f hf ⟨s, hs⟩
    exact ⟨_, hs.inv hn (spinLift_fst_mem hr.le hf)⟩

private theorem LiftForm.phase_eq {n : ℕ} {r : ℝ} {G : Perm ℂ × Perm SpinBundle}
    {s : ℂ → ℂ} (hs : LiftForm n r G s) : spinLiftPhase G = s := by
  funext z
  have h := congrArg (fun x : SpinBundle ↦ x.2 0) (hs.apply_frame z ![1, 0])
  rw [affineFrame_mulVec_first, phaseDiagonal_mulVec_first, affineFrame_mulVec_first] at h
  exact h

private theorem spinLift_form {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) :
    LiftForm n r G (spinLiftPhase G) := by
  obtain ⟨s, hs⟩ := exists_spinLift_form hn hr hG
  rwa [hs.phase_eq]

/-- The identity lift has phase one at every point. -/
@[simp]
theorem spinLiftPhase_one (z : ℂ) : spinLiftPhase 1 z = 1 :=
  rfl

/-- The fibre phase of a generator is the phase selected by its disk test. -/
theorem spinLiftPhase_spinLiftGenerator {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (z : ℂ) :
    spinLiftPhase (spinLiftGenerator n r c) z = spinGatePhase c (encode n r) z :=
  congrFun (liftForm_generator hn hr hc).phase_eq z

/-- Phases multiply along composition, with the second planar image used to evaluate the
first phase. -/
theorem spinLiftPhase_mul {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G H : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (hH : H ∈ spinLiftGroup n r)
    (z : ℂ) : spinLiftPhase (G * H) z = spinLiftPhase G (H.1 z) * spinLiftPhase H z :=
  congrFun ((spinLift_form hn hr hG).mul (spinLift_form hn hr hH)
    (spinLift_fst_mem hr.le hH)).phase_eq z

/-- The inverse phase is the reciprocal of the phase at the inverse planar image. -/
theorem spinLiftPhase_inv {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) :
    spinLiftPhase G⁻¹ z = (spinLiftPhase G (G.1.symm z))⁻¹ :=
  congrFun ((spinLift_form hn hr hG).inv hn (spinLift_fst_mem hr.le hG)).phase_eq z

/-- The fibre phase of an order-`n` lift is a `2n`-th root of unity. -/
theorem spinLiftPhase_pow {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) :
    spinLiftPhase G z ^ (2 * n) = 1 := by
  exact (spinLift_form hn hr hG).pow_eq_one z

/-- Above a fixed point of the planar permutation, taking a power of the lift raises
its phase to that power. -/
theorem spinLiftPhase_pow_of_fixed {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) {z : ℂ}
    (hz : G.1 z = z) (k : ℕ) : spinLiftPhase (G ^ k) z = spinLiftPhase G z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, spinLiftPhase_mul hn hr ((spinLiftGroup n r).pow_mem hG k) hG, hz, ih]

/-- In affine-frame coordinates, a lifted permutation transports the base point and multiplies
the two fibre coordinates by the phase and its conjugate. -/
theorem spinLift_apply_affineFrame {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) (v : SpinFiber) :
    G.2 (z, affineFrame z *ᵥ v) =
      (G.1 z, affineFrame (G.1 z) *ᵥ
        (diagonal ![spinLiftPhase G z, conj (spinLiftPhase G z)] *ᵥ v)) := by
  exact (spinLift_form hn hr hG).apply_frame z v

/-- The first frame vector is carried to the first frame vector scaled by the phase. -/
theorem spinLift_apply_first_frame_vec {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) :
    G.2 (z, ![1, 0]) = (G.1 z, ![spinLiftPhase G z, 0]) := by
  simpa only [affineFrame_mulVec_first, phaseDiagonal_mulVec_first] using
    spinLift_apply_affineFrame hn hr hG z ![1, 0]

/-- Finitely many disk tests determine the fibre phase and the planar affine formula at a seed. -/
theorem exists_diskTests_spinLiftPhase {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) :
    ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
      ∀ y, (∀ t ∈ T, t ∈ diskTestSignature n r z ↔ t ∈ diskTestSignature n r y) →
        spinLiftPhase G y = spinLiftPhase G z ∧
          G.1 y = G.1 z + spinLiftPhase G z ^ 2 * (y - z) := by
  exact (spinLift_form hn hr hG).local_affine z

/-- A phase whose square differs from one in a lift fixing the plane isolates its base point
by finitely many disk tests. -/
theorem finitelyIsolated_of_pure_spinLiftPhase_sq_ne_one {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r) {z : ℂ}
    (hz : spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 ≠ 1) : FinitelyIsolated n r z := by
  obtain ⟨T, hT⟩ := exists_diskTests_spinLiftPhase hn hr hG z
  refine ⟨T, fun y hy ↦ ?_⟩
  have h : y = z + spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 * (y - z) := (hT y hy).2
  have hm : (spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 - 1) * (y - z) = 0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hz))

/-- A phase whose square differs from one in a lift fixing the plane forces algebraicity of
the radius. -/
theorem isAlgebraic_of_pure_spinLiftPhase_sq_ne_one {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r) {z : ℂ}
    (hz : spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 ≠ 1) : IsAlgebraic ℚ r := by
  exact isAlgebraic_of_finitelyIsolated hn hr (finitelyIsolated_of_pure_spinLiftPhase_sq_ne_one
    hn hr hG hz)

/-- At a point that cannot be isolated by finitely many disk tests, the fibre phase of any
lift fixing the plane has square one. -/
theorem pure_spinLiftPhase_sq_eq_one_of_not_finitelyIsolated {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r) {z : ℂ}
    (hz : ¬ FinitelyIsolated n r z) : spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 = 1 := by
  by_contra h
  exact hz (finitelyIsolated_of_pure_spinLiftPhase_sq_ne_one hn hr hG h)

/-- A lift fixing the plane with all squared phases equal to one acts by fibrewise signs. -/
theorem exists_signPerm_of_pure_spinLift_of_phase_sq_eq_one {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r)
    (hphase : ∀ z : ℂ, spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 = 1) :
    ∃ S : Set ℂ, G = signPerm S := by
  classical
  let S : Set ℂ := {z | spinLiftPhase ((1 : Perm ℂ), G) z = -1}
  refine ⟨S, Perm.ext fun ⟨z, v⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := affineFrame_mulVec_surjective z v
  have h := spinLift_apply_affineFrame hn hr hG z w
  have hsign : spinLiftPhase ((1 : Perm ℂ), G) z = 1 ∨
      spinLiftPhase ((1 : Perm ℂ), G) z = -1 := sq_eq_one_iff.mp (hphase z)
  change G (z, affineFrame z *ᵥ w) = signPerm S (z, affineFrame z *ᵥ w)
  rcases hsign with hpos | hneg
  · have hz : z ∉ S := by norm_num [S, hpos]
    simpa only [signPerm_apply, ite_eq_right hz, hpos, phaseDiagonal_one, one_mulVec,
      Perm.one_apply] using h
  · have hz : z ∈ S := hneg
    simpa only [signPerm_apply, ite_eq_left hz, hneg, phaseDiagonal_neg_one, neg_mulVec,
      one_mulVec, mulVec_neg, Perm.one_apply] using h

/-- When no point is finitely isolated, a lift fixing the plane acts by fibrewise signs. -/
theorem exists_signPerm_of_pure_spinLift_of_not_finitelyIsolated {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r)
    (hno : ∀ z : ℂ, ¬ FinitelyIsolated n r z) : ∃ S : Set ℂ, G = signPerm S := by
  exact exists_signPerm_of_pure_spinLift_of_phase_sq_eq_one hn hr hG fun z ↦
    pure_spinLiftPhase_sq_eq_one_of_not_finitelyIsolated hn hr hG (hno z)

/-- At a transcendental radius, every lift fixing the plane acts by fibrewise signs. -/
theorem exists_signPerm_of_pure_spinLift_of_not_isAlgebraic {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r)
    (htr : ¬ IsAlgebraic ℚ r) : ∃ S : Set ℂ, G = signPerm S := by
  exact exists_signPerm_of_pure_spinLift_of_not_finitelyIsolated hn hr hG fun _ h ↦
    htr (isAlgebraic_of_finitelyIsolated hn hr h)

end TDCSG.Family

end
