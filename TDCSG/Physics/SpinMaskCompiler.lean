/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinMask
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The disk commutator compiler

If exactly one site of a strict left register meets the right disk, and both right
half-order powers move it strictly out of the left disk, signed commutators implement
the cycles through that site, the spare, and each remaining site. The chosen
transported frames retain every spinor exactly.
-/

@[expose] public section

open Equiv Metric Set ZMod TDCSG.Family

namespace TDCSG.Physics.SpinMask

noncomputable section

variable {N M : ℕ} [NeZero N] {R : ℝ}

/-- A strict one-point contact, with a spare at the half-order right image of zero. -/
structure Contact (N M : ℕ) [NeZero N] (R : ℝ) extends Register N R where
  mark : ∀ i, dist (site i) rightCenter < R ↔ i = 0
  exit : R < dist (rightPower M R (site 0)) leftCenter
  exit_inv : R < dist ((rightPower M R)⁻¹ (site 0)) leftCenter

/-- The one-point contact exists at every radius strictly between one and two. -/
theorem exists_contact (hM : 2 ≤ M) (hR : 1 < R) (hR₂ : R < 2) :
    Nonempty (Contact N M R) := by
  obtain ⟨P, v, hv₀, hv, _, hm⟩ := radial_register (N := N) hR hR₂.ne
    (show |2 - R| < |2 - R| + 1 by linarith)
  have hmark (i : ZMod N) : dist (P.site i) rightCenter < R ↔ i = 0 := by
    simpa [hR₂] using hm i
  have he := radial_exit hM hR₂ (show |v| < R by rw [← hv 0]; exact P.left 0)
    (show leftCenter + (v : ℂ) ∈ rightDisk R by
      rw [← hv₀]
      exact mem_closedBall.mpr ((hmark 0).mpr rfl).le)
  rw [← hv₀] at he
  exact ⟨⟨P, hmark, he.1, he.2⟩⟩

/-- Nonzero left labels on the working register. -/
abbrev NonzeroLabel (N : ℕ) := { i : ZMod N // i ≠ 0 }

/-- The two spares are the left contact and its right image. -/
abbrev Label (N : ℕ) := Bool ⊕ NonzeroLabel N

/-- The disk-word commutator sending zero to the spare, the spare to `i`, and `i` to zero. -/
def commuteWord (M i : ℕ) : Word :=
  [(true, ((M / 2 : ℕ) : ℤ)), (false, (i : ℤ)),
    (true, -((M / 2 : ℕ) : ℤ)), (false, -(i : ℤ))]

/-- The selected lift of the left generator. -/
def leftLift (N M : ℕ) (R : ℝ) : Perm SpinBundle := (gate N M R false).2

/-- The selected lift of the clockwise right half-order power. -/
def rightLift (N M : ℕ) (R : ℝ) : Perm SpinBundle :=
  (gate N M R true).2 ^ (M / 2)

/-- A chart over each site is transported from zero by the selected left or right power. -/
def Contact.frame (P : Contact N M R) (x : Label N) (v : SpinFiber) : SpinBundle :=
  match x with
  | .inl false => (P.site 0, v)
  | .inl true => rightLift N M R (P.site 0, v)
  | .inr i => (leftLift N M R ^ i.val.val) (P.site 0, v)

private theorem gate_idle {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {c : ℂ} {x : SpinBundle}
    (h : r < dist x.1 c) :
    (spinLiftGenerator n r c).2 x = x := by
  obtain ⟨z, v⟩ := x
  have hnot : z ∉ closedBall c r := mem_closedBall.not.mpr h.not_ge
  simp only [spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr]
  rw [diskPerm_apply, diskRotation_of_notMem hnot,
    spinMatrix_of_notMem (by rwa [norm_encode_sq n hr]), Matrix.one_mulVec]

omit [NeZero N] in
private theorem left_idle (hR : 0 ≤ R) {x : SpinBundle}
    (h : R < dist x.1 leftCenter) (k : ℤ) :
    (leftLift N M R ^ k) x = x :=
  Perm.zpow_apply_eq_self_of_apply_eq_self (gate_idle hR h) k

omit [NeZero N] in
private theorem right_idle (hR : 0 ≤ R) {x : SpinBundle}
    (h : R < dist x.1 rightCenter) :
    rightLift N M R x = x ∧ (rightLift N M R)⁻¹ x = x := by
  have he : rightLift N M R x = x := Perm.pow_apply_eq_self_of_apply_eq_self
    (gate_idle hR h) _
  exact ⟨he, Perm.inv_eq_iff_eq.mpr he.symm⟩

omit [NeZero N] in
private theorem left_frame_fst (hR : 0 ≤ R) (k : ℤ) (x : SpinBundle) :
    ((leftLift N M R ^ k) x).1 = (permA N R ^ k) x.1 := by
  have h := eval_fst (N := N) (M := M) (R := R) [(false, k)] x
  rw [eval_single, gate_zpow_snd, gate_zpow_fst hR] at h
  exact h

omit [NeZero N] in
private theorem right_frame_fst (hR : 0 ≤ R) (k : ℤ) (x : SpinBundle) :
    (((gate N M R true).2 ^ k) x).1 = (permB M R ^ k) x.1 := by
  have h := eval_fst (N := N) (M := M) (R := R) [(true, k)] x
  rw [eval_single, gate_zpow_snd, gate_zpow_fst hR] at h
  exact h

private theorem neg_pow_base (P : Register N R) (i : ZMod N) (j : ZMod N) :
    (permA N R ^ (-(i.val : ℤ))) (P.site j) = P.site (j - i) := by
  rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, P.pow, natCast_zmod_val, sub_add_cancel]

/-- A frame has the stated plane point, independently of the transported spinor. -/
theorem Contact.frame_fst (hR : 0 ≤ R) (P : Contact N M R) (x : Label N) (v : SpinFiber) :
    (P.frame x v).1 = match x with
      | .inl false => P.site 0
      | .inl true => rightPower M R (P.site 0)
      | .inr i => P.site i.val := by
  rcases x with (_ | _) | i
  · rfl
  · simpa only [Contact.frame, rightLift, rightPower, zpow_natCast] using
      right_frame_fst (N := N) (M := M) hR ((M / 2 : ℕ) : ℤ) (P.site 0, v)
  · have h := left_frame_fst (N := N) (M := M) hR (i.val.val : ℤ) (P.site 0, v)
    rw [Prod.fst, zpow_natCast, zpow_natCast, P.toRegister.pow, zero_add, natCast_zmod_val] at h
    exact h

/-- Three-cycle of the two spare labels and one working label. -/
def cycle (i : NonzeroLabel N) : Perm (Label N) :=
  Equiv.swap (.inl false) (.inr i) * Equiv.swap (.inl false) (.inl true)

omit [NeZero N] in
private theorem commuteWord_eval {i : ℕ} :
    (eval N M R (commuteWord M i)).2 =
      rightLift N M R * leftLift N M R ^ i * (rightLift N M R)⁻¹ *
        (leftLift N M R ^ i)⁻¹ := by
  change (gate N M R true ^ ((M / 2 : ℕ) : ℤ)).2 *
    ((gate N M R false ^ (i : ℤ)).2 *
      ((gate N M R true ^ (-((M / 2 : ℕ) : ℤ))).2 *
        ((gate N M R false ^ (-(i : ℤ))).2 * (1 : Lift).2))) = _
  rw [gate_zpow_snd, gate_zpow_snd, gate_zpow_snd, gate_zpow_snd]
  simp only [zpow_natCast, zpow_neg, leftLift, rightLift, mul_assoc]
  rfl

/-- The disk commutator implements its three-cycle in the transported spin frames. -/
theorem Contact.cycle_action (hR : 0 ≤ R) (P : Contact N M R)
    (i : NonzeroLabel N) (x : Label N) (v : SpinFiber) :
    (eval N M R (commuteWord M i.val.val)).2 (P.frame x v) =
      P.frame (cycle i x) v := by
  classical
  let a := leftLift N M R ^ i.val.val
  let d := rightLift N M R
  let z : SpinBundle := (P.site 0, v)
  have hcycle : (eval N M R (commuteWord M i.val.val)).2 = d * a * d⁻¹ * a⁻¹ :=
    commuteWord_eval
  have ha (j : ℤ) : ((leftLift N M R ^ j) z).1 = (permA N R ^ j) (P.site 0) :=
    left_frame_fst hR j z
  have hd (j : ℤ) : (((gate N M R true).2 ^ j) z).1 = (permB M R ^ j) (P.site 0) :=
    right_frame_fst hR j z
  have hout (j : ZMod N) (hj : j ≠ 0) : R < dist (P.site j) rightCenter :=
    lt_of_le_of_ne (le_of_not_gt ((P.mark j).not.mpr hj)) (P.clear j).symm
  have hf (j : NonzeroLabel N) :
      (a⁻¹ (P.frame (.inr j) v)).1 = P.site (j.val - i.val) := by
    have h := left_frame_fst (N := N) (M := M) hR (-(i.val.val : ℤ)) (P.frame (.inr j) v)
    rw [P.frame_fst hR, neg_pow_base P.toRegister, zpow_neg, zpow_natCast] at h
    exact h
  rw [hcycle]
  simp only [Perm.mul_apply]
  rcases x with (_ | _) | j
  · change d (a (d⁻¹ (a⁻¹ z))) = P.frame (cycle i (.inl false)) v
    have hbase : (a⁻¹ z).1 = P.site (-i.val) := by
      have h := ha (-(i.val.val : ℤ))
      rw [neg_pow_base P.toRegister, zero_sub, zpow_neg, zpow_natCast] at h
      exact h
    rw [(right_idle hR (hbase.symm ▸ hout _ (neg_ne_zero.mpr i.property))).2]
    rw [show a (a⁻¹ z) = z from a.apply_symm_apply z]
    simp [cycle, Contact.frame, d, z, Equiv.swap_apply_def]
  · change d (a (d⁻¹ (a⁻¹ (d z)))) = P.frame (cycle i (.inl true)) v
    have he : R < dist (d z).1 leftCenter := by
      rw [show (d z).1 = rightPower M R (P.site 0) from by
        simpa only [d, rightLift, rightPower, zpow_natCast] using hd ((M / 2 : ℕ) : ℤ)]
      exact P.exit
    rw [show a⁻¹ (d z) = d z by
      simpa only [a, zpow_neg, zpow_natCast] using
        left_idle (N := N) (M := M) hR he (-(i.val.val : ℤ))]
    rw [show d⁻¹ (d z) = z from d.symm_apply_apply z]
    have he' : R < dist (a z).1 rightCenter := by
      rw [show (a z).1 = P.site i.val from P.frame_fst hR (.inr i) v]
      exact hout _ i.property
    rw [(right_idle hR he').1]
    simp [cycle, Contact.frame, a, z]
  · by_cases hji : j = i
    · subst j
      change d (a (d⁻¹ (a⁻¹ (a z)))) = P.frame (cycle i (.inr i)) v
      rw [show a⁻¹ (a z) = z from a.symm_apply_apply z]
      have he : R < dist (d⁻¹ z).1 leftCenter := by
        rw [show (d⁻¹ z).1 = (rightPower M R)⁻¹ (P.site 0) from by
          simpa only [d, rightLift, rightPower, zpow_neg, zpow_natCast]
            using hd (-((M / 2 : ℕ) : ℤ))]
        exact P.exit_inv
      rw [show a (d⁻¹ z) = d⁻¹ z by
        simpa only [a, zpow_natCast] using
          left_idle (N := N) (M := M) hR he (i.val.val : ℤ)]
      rw [show d (d⁻¹ z) = z from d.apply_symm_apply z]
      simp [cycle, Contact.frame, z, Equiv.swap_apply_def]
    · have hn : j.val - i.val ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hji)
      rw [(right_idle hR ((hf j).symm ▸ hout _ hn)).2,
        show a (a⁻¹ (P.frame (.inr j) v)) = _ from a.apply_symm_apply _]
      rw [(right_idle hR ((P.frame_fst hR (.inr j) v).symm ▸ hout _ j.property)).1]
      simp [cycle, Contact.frame, Equiv.swap_apply_def, hji]

/-- A disk word realizes a finite permutation while preserving every transported spinor. -/
def Contact.Realizes (P : Contact N M R) (w : Word) (σ : Perm (Label N)) : Prop :=
  ∀ x v, (eval N M R w).2 (P.frame x v) = P.frame (σ x) v

private theorem Contact.Realizes.append {P : Contact N M R} {w u : Word}
    {σ τ : Perm (Label N)} (hw : P.Realizes w σ) (hu : P.Realizes u τ) :
    P.Realizes (w ++ u) (σ * τ) := by
  intro x v
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, hu, hw, Perm.mul_apply]

private theorem Contact.Realizes.undo {P : Contact N M R} {w : Word} {σ : Perm (Label N)}
    (hw : P.Realizes w σ) : P.Realizes (undo w) σ⁻¹ := by
  intro x v
  rw [eval_undo]
  change (eval N M R w).2.symm (P.frame x v) = _
  apply (eval N M R w).2.injective
  rw [Equiv.apply_symm_apply, hw, show σ (σ⁻¹ x) = x from σ.apply_symm_apply x]

/-- Extend a working permutation by swapping the two spares exactly for odd sign. -/
def spareExtension (σ : Perm (NonzeroLabel N)) : Perm (Label N) :=
  Equiv.sumCongr (if Perm.sign σ = 1 then 1 else Equiv.swap false true) σ

private theorem spareExtension_mul (σ τ : Perm (NonzeroLabel N)) :
    spareExtension (σ * τ) = spareExtension σ * spareExtension τ := by
  rw [spareExtension, spareExtension, spareExtension, Perm.sumCongr_mul, Perm.sign_mul]
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;>
    rcases Int.units_eq_one_or (Perm.sign τ) with ht | ht <;>
    simp [hs, ht]

private theorem cycle_pair_swap {i j : NonzeroLabel N} (hij : i ≠ j) :
    (cycle i)⁻¹ * cycle j * (cycle i)⁻¹ = spareExtension (Equiv.swap i j) := by
  classical
  apply Perm.ext
  intro x
  simp only [spareExtension, Perm.sign_swap hij, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte,
    cycle, mul_inv_rev, Equiv.swap_inv, Perm.mul_apply, Equiv.sumCongr_apply]
  rcases x with (_ | _) | x
  · simp [Equiv.swap_apply_def, hij]
  · simp [Equiv.swap_apply_def]
  · by_cases hi : x = i
    · subst x
      simp [Equiv.swap_apply_def, Ne.symm hij]
    · by_cases hj : x = j
      · subst x
        simp [Equiv.swap_apply_def, Ne.symm hij]
      · simp [Equiv.swap_apply_def, hi, hj]

/-- Every permutation of the nonzero left sites has a literal signed disk word with
the forced spare parity and no residual spin sign in any register frame. -/
theorem Contact.compile (hR : 0 ≤ R) (P : Contact N M R) (σ : Perm (NonzeroLabel N)) :
    ∃ w, P.Realizes w (spareExtension σ) := by
  classical
  refine Perm.swap_induction_on' (motive := fun τ ↦ ∃ w, P.Realizes w (spareExtension τ)) σ ?_ ?_
  · refine ⟨[], fun x v ↦ ?_⟩
    simp [spareExtension, eval]
  · intro τ i j hij hτ
    obtain ⟨u, hu⟩ := hτ
    let v := commuteWord M i.val.val
    let w := commuteWord M j.val.val
    have hv : P.Realizes v (cycle i) := P.cycle_action hR i
    have hw : P.Realizes w (cycle j) := P.cycle_action hR j
    have hs := (hv.undo.append hw).append hv.undo
    rw [cycle_pair_swap hij] at hs
    refine ⟨u ++ (undo v ++ w ++ undo v), ?_⟩
    rw [spareExtension_mul]
    exact hu.append hs

/-- The spare initially at the left contact stays in the left disk exactly when the
supplied working permutation is even. -/
theorem Contact.spare_read (hR : 0 ≤ R) (P : Contact N M R) {w : Word}
    {σ : Perm (NonzeroLabel N)} (hw : P.Realizes w (spareExtension σ)) :
    (eval N M R w).1 (P.site 0) ∈ leftDisk R ↔ Perm.sign σ = 1 := by
  have h := congrArg Prod.fst (hw (.inl false) (0 : SpinFiber))
  rw [eval_fst, P.frame_fst hR] at h
  change (eval N M R w).1 (P.site 0) = _ at h
  rw [h]
  by_cases hσ : Perm.sign σ = 1
  · simpa [spareExtension, hσ, leftDisk, mem_closedBall, P.frame_fst hR] using (P.left 0).le
  · simp [spareExtension, hσ, leftDisk, mem_closedBall, P.frame_fst hR, P.exit.not_ge]

/-- The signed disk compiler and its spare readout are simultaneously available on a
single contact for every strict overlap below two. -/
theorem compile_below_two (hM : 2 ≤ M) (hR : 1 < R) (hR₂ : R < 2) :
    ∃ P : Contact N M R, ∀ σ : Perm (NonzeroLabel N), ∃ w,
      P.Realizes w (spareExtension σ) ∧
      ((eval N M R w).1 (P.site 0) ∈ leftDisk R ↔ Perm.sign σ = 1) := by
  obtain ⟨P⟩ := exists_contact (N := N) hM hR hR₂
  have hpos : 0 ≤ R := by linarith
  refine ⟨P, fun σ ↦ ?_⟩
  obtain ⟨w, hw⟩ := P.compile hpos σ
  exact ⟨w, hw, P.spare_read hpos hw⟩

/-- The cycle words have even image. Consequently every product preserving the two
register parts has the same sign on the working labels and the spare pair. -/
theorem forced_spare_sign (τ : Perm Bool) (σ : Perm (NonzeroLabel N))
    (h : Equiv.sumCongr τ σ ∈
      Subgroup.closure (Set.range (cycle : NonzeroLabel N → Perm (Label N)))) :
    Perm.sign τ = Perm.sign σ := by
  have hg : Set.range (cycle : NonzeroLabel N → Perm (Label N)) ⊆
      (MonoidHom.ker (Perm.sign (α := Label N)) : Set (Perm (Label N))) := by
    rintro _ ⟨i, rfl⟩
    simp [cycle]
  have hk := (Subgroup.closure_le (MonoidHom.ker (Perm.sign (α := Label N)))).mpr hg h
  rw [MonoidHom.mem_ker, Perm.sign_sumCongr] at hk
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · simpa [hs] using hk
  · rw [hs] at hk
    simpa [hs] using (eq_mul_inv_iff_mul_eq.mpr hk)

end
end TDCSG.Physics.SpinMask
end
