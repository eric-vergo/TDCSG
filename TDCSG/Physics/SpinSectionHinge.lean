/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionSplit
public import TDCSG.Physics.HingeFrames

/-! # A compatible choice of actual disk words on the full hinge fibres -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] {p : Perm ι} {s : ι → ℂˣ}

open Matrix TDCSG.Family HingeSpin SpinMask
open scoped ComplexConjugate

variable {N M : ℕ} {R : ℝ} (P : Register ι N M R)

/-- Record one actual word on every spinor in the moving affine frames. -/
def Acts (w : Word) (q : Perm ι) (v : ι → ℂˣ) : Prop :=
  ∀ i (x : SpinFiber), P.restriction w i (affineFrame (P.site i) *ᵥ x) =
    (P.site (q i), affineFrame (P.site (q i)) *ᵥ (spinPhaseMatrix 0 (v i) *ᵥ x))

private theorem act_position {w : Word} (h : Acts P w p s) (i : ι) :
    (eval N M R w).1 (P.site i) = P.site (p i) := by
  simpa only [Register.restriction, eval_fst] using congrArg Prod.fst (h i 0)

private theorem act_unique {w u : Word} (hw : Acts P w p s) (hu : Acts P u p s)
    (i : ι) (x : SpinFiber) : P.restriction w i x = P.restriction u i x := by
  have he : affineFrame (P.site i) * affineFrame (-P.site i) = 1 := by
    simp [affineFrame, one_fin_two]
  have h := (hw i (affineFrame (-P.site i) *ᵥ x)).trans
    (hu i (affineFrame (-P.site i) *ᵥ x)).symm
  simpa only [mulVec_mulVec, he, one_mulVec] using h

private theorem act_mul {w u : Word} {q : Perm ι} {v : ι → ℂˣ}
    (hw : Acts P w p s) (hu : Acts P u q v) :
    Acts P (w ++ u) (p * q) (fun i ↦ s (q i) * v i) := by
  unfold Acts Register.restriction at *
  intro i x
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, hu, hw, Perm.mul_apply,
    mulVec_mulVec x (spinPhaseMatrix _ _) (spinPhaseMatrix _ _), spinPhaseMatrix_mul,
    Units.val_mul]

private theorem act_inv {w : Word} (hw : Acts P w p s) :
    Acts P (undo w) p⁻¹ (fun i ↦ (s (p⁻¹ i))⁻¹) := by
  unfold Acts Register.restriction at *
  intro i x
  rw [eval_undo, Prod.snd_inv, Perm.inv_def, Perm.inv_def]
  apply (eval N M R w).2.symm_apply_eq.mpr
  rw [hw, p.apply_symm_apply, mulVec_mulVec x (spinPhaseMatrix _ _) (spinPhaseMatrix _ _),
    spinPhaseMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, spinPhaseMatrix_one,
    one_mulVec]

variable [DecidableEq ι] {a : Turn ι}

private theorem act_gate (b : Bool) (hp : a.p = P.turn b)
    (hv : ∀ i, (a.phase i : ℂ) = scalarPhase P b i) :
    Acts P [(b, 1)] a.p a.phase := by
  intro i x
  rw [hp, hv, ← P.step, Register.restriction, eval_single, zpow_one]
  simp only [gate, spinLiftGenerator, spinBundlePerm_apply, mulVec_mulVec,
    spinMatrix_mul_affineFrame, scalarPhase, order, diagonal_vec2, spinPhaseMatrix,
    mul_zero]

private theorem disk (b : Bool) (hb : 2 ≤ order N M b) :
    ∃ a : Turn ι, a.p = P.turn b ∧ a.p.support.card = order N M b ∧
      (∀ i, i ∈ a.p.support ↔ P.active b i) ∧ Acts P [(b, 1)] a.p a.phase := by
  classical
  have hj : P.turn b P.joint ≠ P.joint := by
    intro he
    have hcard : order N M b = 1 := by
      rw [← P.card_active, Nat.card_eq_one_iff_exists]
      refine ⟨⟨P.joint, P.active_joint b⟩, fun i ↦ ?_⟩
      obtain ⟨k, hk⟩ := P.reachable b i i.property
      exact Subtype.ext (hk.symm.trans (Perm.pow_apply_eq_self_of_apply_eq_self he k))
    omega
  have hs (i : ι) : i ∈ (P.turn b).support ↔ P.active b i := by
    rw [Perm.mem_support]
    constructor
    · exact fun hi ↦ of_not_not fun hn ↦ hi (P.turn_fixed b i hn)
    intro hi hf
    obtain ⟨k, hk⟩ := P.reachable b i hi
    apply hj
    apply (P.turn b ^ k).injective
    rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hk, hf]
  have hc : (P.turn b).IsCycle := by
    refine ⟨P.joint, hj, fun i hi ↦ ?_⟩
    obtain ⟨k, hk⟩ := P.reachable b i ((hs i).mp (Perm.mem_support.mpr hi))
    exact ⟨k, by simpa using hk⟩
  have hcard : (P.turn b).support.card = order N M b := by
    have he : (P.turn b).support = Finset.univ.filter (P.active b) := by
      ext i
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact P.card_active b
  let z := Units.mk0 (phase (encode (order N M b) R))
    (norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero))
  have hlap : z ^ (P.turn b).support.card = -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hcard, Units.val_neg, Units.val_one]
    change phase (encode (order N M b) R) ^ order N M b = -1
    rw [phase_encode _ P.radius_pos, ← Complex.exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (P.order_ne_zero b)), Complex.exp_neg_pi_mul_I]
  let c : Turn ι := ⟨_, hc, z, hlap⟩
  refine ⟨c, rfl, hcard, hs, act_gate P b rfl fun i ↦ ?_⟩
  simp only [Turn.phase, c, hs, scalarPhase, spinGatePhase, norm_encode_sq _ P.radius_pos.le,
    P.mem_closedBall_iff, apply_ite Units.val, Units.val_one, z, Units.val_mk0]

private theorem words (f : Bool → Turn ι) (hf : ∀ b, Acts P [(b, 1)] (f b).p (f b).phase)
    (h : Reach (Set.range f) p s) : ∃ w, Acts P w p s := by
  induction h with
  | one => exact ⟨[], by simp [Acts, Register.restriction]⟩
  | step ha =>
    obtain ⟨b, rfl⟩ := ha
    exact ⟨_, hf b⟩
  | mul _ _ ih ik =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ := ik
    exact ⟨_, act_mul P hw hv⟩
  | inv _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, act_inv P hw⟩

omit [DecidableEq ι] in
/-- Select one actual word per position. Composition agrees on both spin lines and all
their superpositions at every registered site. -/
theorem hinge (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ w : P.positionGroup → Word,
      (∀ p i, (eval N M R (w p)).1 (P.site i) = P.site (p.val i)) ∧
      (∀ p q i v, P.restriction (w (p * q)) i v = P.restriction (w p ++ w q) i v) := by
  classical
  choose f hf hcard hsup hact using fun b ↦ disk P b (by cases b <;> assumption)
  have hj : (f false).p.support ∩ (f true).p.support = {P.joint} := by
    ext i
    rw [Finset.mem_inter, hsup, hsup, Finset.mem_singleton]
    exact P.overlap i
  have hall : (f false).p.support ∪ (f true).p.support = Finset.univ := by
    ext i
    simp only [Finset.mem_union, hsup, Finset.mem_univ, iff_true]
    exact P.cover i
  have ht : Tree Finset.univ (Set.range f) := by
    have hr : Set.range f = insert (f true) {f false} := by
      ext a
      simp [or_comm]
    rw [← hall, hr]
    exact (Tree.first _).attach _ _ hj
  have hnt : (Set.range f).Nontrivial := by
    refine ⟨_, ⟨false, rfl⟩, _, ⟨true, rfl⟩, fun h ↦ ?_⟩
    have hc := hcard false
    rw [← h, Finset.inter_self] at hj
    rw [hj, Finset.card_singleton] at hc
    exact (show (1 : ℕ) < N from hN).ne hc
  have hpos : P.positionGroup ≤ position (Set.range f) := by
    rw [P.positionGroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    rw [← hf]
    exact mem_position ⟨b, rfl⟩
  have hsplit : Splits (Set.range f) := by
    rw [ht.splits_iff hnt]
    rcases Nat.even_or_odd N with hn | hn
    · rcases Nat.even_or_odd M with hm | hm
      · right
        have hc := Finset.card_union_add_card_inter (f false).p.support (f true).p.support
        rw [hall, hj, Finset.card_univ, Finset.card_singleton, hcard, hcard] at hc
        change Fintype.card ι + 1 = N + M at hc
        rw [Nat.odd_iff]
        rw [Nat.even_iff] at hn hm
        omega
      · exact .inl ⟨f true, ⟨true, rfl⟩, by rw [hcard]; exact hm⟩
    · exact .inl ⟨f false, ⟨false, rfl⟩, by rw [hcard]; exact hn⟩
  obtain ⟨v, hv, hmul⟩ := hsplit
  let g (p : P.positionGroup) : position (Set.range f) := ⟨p, hpos p.property⟩
  choose w hw using fun p ↦ words P f hact (hv (g p))
  refine ⟨w, fun p ↦ act_position P (hw p), fun p q ↦ ?_⟩
  have he : v (g (p * q)) = fun i ↦ v (g p) (q.val i) * v (g q) i :=
    funext (hmul (g p) (g q))
  exact act_unique P (hw (p * q)) (he.symm ▸ act_mul P (hw p) (hw q))

end TDCSG.Physics.SpinSection
