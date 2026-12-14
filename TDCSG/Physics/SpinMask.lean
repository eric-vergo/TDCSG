/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinMaskGeometry

/-!
# Arbitrary spin signs on a strict disk register

For every pair of orders at least two and every radius above one, one signed disk word
selects any requested set of signs on a strict left orbit. Its plane action is globally
the identity and its fibre action is constant on an open neighborhood of each site.
-/

@[expose] public section

open Equiv Filter Metric Set Topology ZMod TDCSG.Family

namespace TDCSG.Physics.SpinMask

noncomputable section

variable {N M : ℕ} [NeZero N] {R : ℝ}

/-- The word fixes the plane and applies the specified local sign at each register site. -/
def LocalMask (P : Register N R) (M : ℕ) (w : Word) (s : ZMod N → Prop) : Prop := by
  classical
  exact (eval N M R w).1 = 1 ∧ ∀ i, ∀ᶠ z in 𝓝 (P.site i),
    ∀ v : SpinFiber, (eval N M R w).2 (z, v) = (z, if s i then -v else v)

/-- The left generator advances the register by the number of requested forward turns. -/
theorem Register.pow (P : Register N R) (k : ℕ) (i : ZMod N) :
    (permA N R ^ k) (P.site i) = P.site (i + (k : ZMod N)) := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ', Perm.mul_apply, hk, P.step]
    simp [Nat.cast_succ, add_assoc]

omit [NeZero N] in
private theorem eval_left_power (hR : 0 ≤ R) (k : ℕ) :
    (eval N M R [(false, (k : ℤ))]).1 = permA N R ^ k := by
  rw [eval_single, gate_zpow_fst hR, zpow_natCast]
  rfl

private theorem local_test (hR : 0 < R) (P : Register N R) (b : Bool)
    (hb : (if b then M else N) ≠ 0) (u : Word)
    (hc : ∀ i, ContinuousAt (⇑(eval N M R u).1) (P.site i))
    (hrim : ∀ i, dist ((eval N M R u).1 (P.site i)) (center b) ≠ R) :
    LocalMask P M (test b (if b then M else N) u)
      (fun i ↦ dist ((eval N M R u).1 (P.site i)) (center b) < R) := by
  classical
  unfold LocalMask
  rw [eval_test hR b hb]
  refine ⟨rfl, fun i ↦ ?_⟩
  have c : ContinuousAt (fun z ↦ dist ((eval N M R u).1 z) (center b)) (P.site i) :=
    (hc i).dist continuousAt_const
  by_cases h : dist ((eval N M R u).1 (P.site i)) (center b) < R
  · filter_upwards [c.eventually (gt_mem_nhds h)] with z hz
    simp [mem_closedBall, hz.le, h]
  · have h' := lt_of_le_of_ne (le_of_not_gt h) (hrim i).symm
    filter_upwards [c.eventually (lt_mem_nhds h')] with z hz
    simp [mem_closedBall, hz.not_ge, h]

private theorem LocalMask.congr {P : Register N R} {w : Word} {s t : ZMod N → Prop}
    (h : LocalMask P M w s) (he : ∀ i, s i ↔ t i) : LocalMask P M w t := by
  have hst : s = t := funext fun i ↦ propext (he i)
  rwa [← hst]

private theorem LocalMask.mul {P : Register N R} {u w : Word} {s t : ZMod N → Prop}
    (hu : LocalMask P M u s) (hw : LocalMask P M w t) :
    LocalMask P M (u ++ w) (fun i ↦ (s i ↔ ¬t i)) := by
  classical
  refine ⟨by rw [eval_append, Prod.fst_mul, hu.1, hw.1, mul_one], fun i ↦ ?_⟩
  filter_upwards [hu.2 i, hw.2 i] with z hz h'z
  intro v
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, h'z, hz]
  by_cases hs : s i <;> by_cases ht : t i <;> simp [hs, ht]

private theorem local_full_left (hR : 0 < R) (P : Register N R) :
    LocalMask P M (test false N []) (fun _ ↦ True) := by
  have h := local_test (M := M) hR P false (NeZero.ne N) []
    (fun _ ↦ continuousAt_id) (fun i ↦ (P.left i).ne)
  exact h.congr (fun i ↦ iff_true_intro (P.left i))

private theorem all_masks_of_singletons (P : Register N R)
    (h : ∀ j, ∃ w, LocalMask P M w (· = j)) (S : Finset (ZMod N)) :
    ∃ w, LocalMask P M w (· ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], rfl, fun _ ↦ Filter.Eventually.of_forall (fun _ _ ↦ by simp)⟩
  | insert j S hj ih =>
    obtain ⟨w, hw⟩ := h j
    obtain ⟨u, hu⟩ := ih
    refine ⟨w ++ u, (hw.mul hu).congr (fun i ↦ ?_)⟩
    by_cases hi : i = j
    · subst i
      simp [hj]
    · simp [hi]

private theorem Register.continuous_pow (P : Register N R) (k : ℕ) (i : ZMod N) :
    ContinuousAt (⇑(permA N R ^ k)) (P.site i) := by
  simpa only [zpow_natCast, permA] using diskPerm_continuousAt_zpow (NeZero.ne N)
    (P.left i).ne (k : ℤ)

/-- When the actual right power is idle at a site it fixes it in both directions. -/
theorem rightPower_fixed {z : ℂ} (hz : R < dist z rightCenter) :
    rightPower M R z = z ∧ (rightPower M R)⁻¹ z = z := by
  have hh : permB M R z = z :=
    diskRotation_of_notMem (by simpa [rightDisk, mem_closedBall] using hz.not_ge)
  exact ⟨Perm.pow_apply_eq_self_of_apply_eq_self hh _,
    Perm.inv_eq_iff_eq.mpr (Perm.pow_apply_eq_self_of_apply_eq_self hh _).symm⟩

/-- The actual conjugated left turn, using the signed half-order right power. -/
def conjugated (M : ℕ) : Word :=
  [(true, ((M / 2 : ℕ) : ℤ)), (false, 1), (true, -((M / 2 : ℕ) : ℤ))]

omit [NeZero N] in
private theorem conjugated_base (hR : 0 ≤ R) :
    (eval N M R (conjugated M)).1 = rightPower M R * permA N R * (rightPower M R)⁻¹ := by
  change (gate N M R true ^ ((M / 2 : ℕ) : ℤ)).1 *
    ((gate N M R false ^ (1 : ℤ)).1 *
      ((gate N M R true ^ (-((M / 2 : ℕ) : ℤ))).1 * (1 : Lift).1)) = _
  rw [gate_zpow_fst hR, gate_zpow_fst hR, gate_zpow_fst hR,
    zpow_neg, zpow_natCast, zpow_one, ← mul_assoc]
  simp [rightPower, center, permA, permB]

/-- On marked sites the conjugated turn is idle, and on unmarked sites it follows
the left cycle before applying the right power. The two disks are tested strictly. -/
theorem conjugated_apply (hR : 0 < R) (P : Register N R)
    (hexit : ∀ i, dist (P.site i) rightCenter < R →
      R < dist ((rightPower M R)⁻¹ (P.site i)) leftCenter) (i : ZMod N) :
    (eval N M R (conjugated M)).1 (P.site i) =
      if dist (P.site i) rightCenter < R then P.site i else rightPower M R (P.site (i + 1)) := by
  classical
  rw [conjugated_base hR.le]
  simp only [Perm.mul_apply]
  split_ifs with hi
  · have hh : permA N R ((rightPower M R)⁻¹ (P.site i)) =
        (rightPower M R)⁻¹ (P.site i) :=
      diskRotation_of_notMem (mem_closedBall.not.mpr (hexit i hi).not_ge)
    rw [hh]
    exact (rightPower M R).apply_symm_apply _
  · rw [(rightPower_fixed (lt_of_le_of_ne (le_of_not_gt hi) (P.clear i).symm)).2, P.step]

/-- On a right-power image of a register site, the conjugated turn follows the
transported left cycle. Exited marked images are simultaneously fixed by the left turn. -/
theorem conjugated_apply_image (hR : 0 ≤ R) (P : Register N R) (i : ZMod N) :
    (eval N M R (conjugated M)).1 (rightPower M R (P.site i)) =
      rightPower M R (P.site (i + 1)) := by
  rw [conjugated_base hR]
  simp only [Perm.mul_apply]
  rw [show (rightPower M R)⁻¹ (rightPower M R (P.site i)) = P.site i from
    (rightPower M R).symm_apply_apply _, P.step]

/-- A strict exited image lies off the whole left register and is fixed by its turn. -/
theorem Register.exited_image (P : Register N R) {i : ZMod N}
    (h : R < dist (rightPower M R (P.site i)) leftCenter) :
    rightPower M R (P.site i) ∉ Set.range P.site ∧
      permA N R (rightPower M R (P.site i)) = rightPower M R (P.site i) := by
  refine ⟨?_, diskRotation_of_notMem (mem_closedBall.not.mpr h.not_ge)⟩
  rintro ⟨j, he⟩
  exact h.not_gt (he ▸ P.left j)

private theorem conjugated_continuous (hR : 0 < R) (hM : M ≠ 0) (P : Register N R)
    (hexit : ∀ i, dist (P.site i) rightCenter < R →
      R < dist ((rightPower M R)⁻¹ (P.site i)) leftCenter) (i : ZMod N) :
    ContinuousAt (⇑(eval N M R (conjugated M)).1) (P.site i) := by
  let d := rightPower M R
  have cr {z : ℂ} (hz : dist z rightCenter ≠ R) : ContinuousAt (⇑d) z := by
    simpa only [d, rightPower, permB, zpow_natCast] using
      diskPerm_continuousAt_zpow hM hz ((M / 2 : ℕ) : ℤ)
  have cd : ContinuousAt (⇑d⁻¹) (P.site i) := by
    simpa only [d, rightPower, permB, zpow_neg, zpow_natCast] using
      diskPerm_continuousAt_zpow hM (P.clear i) (-((M / 2 : ℕ) : ℤ))
  have ca {z : ℂ} (hz : dist z leftCenter ≠ R) : ContinuousAt (⇑(permA N R)) z := by
    simpa only [zpow_one, permA] using diskPerm_continuousAt_zpow (NeZero.ne N) hz 1
  rw [conjugated_base hR.le]
  change ContinuousAt (fun z ↦ d (permA N R (d⁻¹ z))) (P.site i)
  by_cases hi : dist (P.site i) rightCenter < R
  · have he : R < dist (d⁻¹ (P.site i)) leftCenter := hexit i hi
    have hA : permA N R (d⁻¹ (P.site i)) = d⁻¹ (P.site i) :=
      diskRotation_of_notMem (mem_closedBall.not.mpr he.not_ge)
    have hrim : dist (permA N R (d⁻¹ (P.site i))) rightCenter ≠ R := by
      rw [hA, (rightPower_dist hM _).2]
      exact P.clear i
    exact (cr hrim).comp' (f := fun z ↦ permA N R (d⁻¹ z)) ((ca he.ne').comp' cd)
  · have he : d⁻¹ (P.site i) = P.site i :=
      (rightPower_fixed (lt_of_le_of_ne (le_of_not_gt hi) (P.clear i).symm)).2
    have hrim : dist (permA N R (d⁻¹ (P.site i))) rightCenter ≠ R := by
      rw [he, P.step]
      exact P.clear (i + 1)
    have hlrim : dist (d⁻¹ (P.site i)) leftCenter ≠ R := he.symm ▸ (P.left i).ne
    exact (cr hrim).comp' (f := fun z ↦ permA N R (d⁻¹ z)) ((ca hlrim).comp' cd)

private theorem block_rise {k : ℕ} (hN : 2 ≤ N) (hk : 0 < k) (hkN : k < N)
    (i : ZMod N) :
    (k ≤ i.val ∧ (i + 1).val < k) ↔ i = -1 := by
  have : Fact (1 < N) := ⟨hN⟩
  by_cases hi : i.val + 1 < N
  · have hval : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add_of_lt (by simpa only [ZMod.val_one] using hi), ZMod.val_one]
    have hne : i ≠ -1 := by
      intro e
      have he : (i + 1).val = 0 := by simp [e]
      omega
    simp only [hval, hne, iff_false, not_and]
    omega
  · have hval : (i + 1).val = 0 := by
      rw [ZMod.val_add_of_le (by simpa only [ZMod.val_one] using Nat.le_of_not_gt hi),
        ZMod.val_one, show i.val + 1 = N by have := i.val_lt; omega, Nat.sub_self]
    have he : i = -1 := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero]
      exact hval
    refine ⟨fun _ ↦ he, fun _ ↦ ⟨?_, hval.symm ▸ hk⟩⟩
    have := i.val_lt
    omega

private theorem two_singletons (hN : 2 ≤ N) (hM : 2 ≤ M)
    (P : Register N 2) {k : ℕ} (hk : 0 < k) (hkN : k < N)
    (hmark : ∀ i, dist (P.site i) rightCenter < 2 ↔ i.val < k)
    (hexit : ∀ i, dist (P.site i) rightCenter < 2 →
      2 < dist (rightPower M 2 (P.site i)) leftCenter ∧
      2 < dist ((rightPower M 2)⁻¹ (P.site i)) leftCenter) :
    ∀ j, ∃ w, LocalMask P M w (· = j) := by
  intro j
  let a : ZMod N := -1 - j
  let u : Word := [(false, (a.val : ℤ))]
  have hpos : (0 : ℝ) < 2 := by norm_num
  have he (i : ZMod N) :
      (eval N M 2 (conjugated M ++ u)).1 (P.site i) =
        if (i + a).val < k then P.site (i + a)
        else rightPower M 2 (P.site (i + a + 1)) := by
    rw [eval_append, Prod.fst_mul, Perm.mul_apply, show (eval N M 2 u).1 =
      permA N 2 ^ a.val from eval_left_power hpos.le _, P.pow, natCast_zmod_val,
      conjugated_apply hpos P (fun i hi ↦ (hexit i hi).2)]
    simp only [hmark]
  have hc (i : ZMod N) : ContinuousAt (⇑(eval N M 2 (conjugated M ++ u)).1) (P.site i) := by
    rw [eval_append, Prod.fst_mul, show (eval N M 2 u).1 =
      permA N 2 ^ a.val from eval_left_power hpos.le _]
    have hc' : ContinuousAt (⇑(eval N M 2 (conjugated M)).1) ((permA N 2 ^ a.val) (P.site i)) := by
      rw [P.pow, natCast_zmod_val]
      exact conjugated_continuous hpos (by omega) P (fun i hi ↦ (hexit i hi).2) _
    exact hc'.comp (P.continuous_pow _ i)
  have hdist (i : ZMod N) :
      (dist ((eval N M 2 (conjugated M ++ u)).1 (P.site i)) leftCenter ≠ 2) ∧
      ((¬dist ((eval N M 2 (conjugated M ++ u)).1 (P.site i)) leftCenter < 2) ↔ i = j) := by
    rw [he]
    have hh : i + a = -1 ↔ i = j := by
      rw [show i + a = (i - j) + (-1) by dsimp [a]; abel,
        add_eq_right, sub_eq_zero]
    by_cases hi : (i + a).val < k
    · have hj : i ≠ j := by
        intro hij
        exact (not_le_of_gt hi) ((block_rise hN hk hkN _).mpr (hh.mpr hij)).1
      simp [hi, (P.left _).ne, P.left, hj]
    · have hb : (i + a + 1).val < k ↔ i = j := by
        rw [← hh, ← block_rise hN hk hkN, and_iff_right (not_lt.mp hi)]
      by_cases hnext : (i + a + 1).val < k
      · have hext := (hexit _ ((hmark _).mpr hnext)).1
        rw [ite_eq_right hi]
        exact ⟨hext.ne', iff_of_true hext.not_gt (hb.mp hnext)⟩
      · have hright : 2 < dist (P.site (i + a + 1)) rightCenter :=
          lt_of_le_of_ne (le_of_not_gt ((hmark _).not.mpr hnext)) (P.clear _).symm
        rw [ite_eq_right hi, (rightPower_fixed hright).1]
        simp [P.left, (P.left _).ne, hb.not.mp hnext]
  have ht := local_test hpos P false (NeZero.ne N) (conjugated M ++ u) hc
    (fun i ↦ (hdist i).1)
  refine ⟨test false N [] ++ test false N (conjugated M ++ u),
    ((local_full_left hpos P).mul ht).congr (fun i ↦ ?_)⟩
  simpa only [true_iff, center, Bool.false_eq_true, ↓reduceIte] using (hdist i).2

/-- Every spin sign pattern at every overlapping radius, with global planar
identity and locally constant signs on an injective strict register. -/
theorem exists_masks (hN : 2 ≤ N) (hM : 2 ≤ M) (hR : 1 < R) :
    ∃ P : Register N R, ∀ S : Finset (ZMod N), ∃ w, LocalMask P M w (· ∈ S) := by
  classical
  have hpos : 0 < R := by linarith
  by_cases h₂ : R = 2
  · subst R
    have hε : 0 < √(12 : ℝ) - 2 := by
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
      nlinarith [Real.sqrt_nonneg (12 : ℝ)]
    obtain ⟨P, hp, hmark⟩ := small_block_register (N := N) (k := N / 2)
      (by omega) (by omega) (by omega) hε
    refine ⟨P, all_masks_of_singletons P (two_singletons hN hM P (by omega) (by omega) hmark ?_)⟩
    exact fun i hi ↦ near_center_exit hM (mem_closedBall.mpr hi.le) (hp i)
  · obtain ⟨P, _, _, _, _, hmark⟩ := radial_register (N := N) hR h₂
      (show |2 - R| < |2 - R| + 1 by linarith)
    refine ⟨P, all_masks_of_singletons P (fun j ↦ ?_)⟩
    let a : ZMod N := -j
    let u : Word := [(false, (a.val : ℤ))]
    have hp : (eval N M R u).1 = permA N R ^ a.val := eval_left_power hpos.le _
    have ht := local_test hpos P true (by omega : M ≠ 0) u
      (fun i ↦ by rw [hp]; exact P.continuous_pow _ i)
      (fun i ↦ by rw [hp, P.pow]; exact P.clear _)
    have hs (i : ZMod N) :
        dist ((eval N M R u).1 (P.site i)) (center true) < R ↔ (R < 2 ↔ i = j) := by
      rw [hp, P.pow, natCast_zmod_val, show center true = rightCenter from rfl, hmark,
        show i + a = 0 ↔ i = j by dsimp [a]; rw [← sub_eq_add_neg, sub_eq_zero]]
    by_cases hlt : R < 2
    · exact ⟨test true M u, ht.congr (fun i ↦ (hs i).trans (by simp [hlt]))⟩
    · exact ⟨test false N [] ++ test true M u, ((local_full_left hpos P).mul ht).congr
        (fun i ↦ by simp [hs i, hlt])⟩

end
end TDCSG.Physics.SpinMask
end
