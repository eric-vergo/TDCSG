/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ThresholdContacts
import TDCSG.CriticalRadius.AnnulusSize
import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.Finiteness

/-!
# A lower bound for the gap at frame thresholds

An injective critical switch walk must visit the annulus outside a frame threshold in every
sufficiently long block. If the annulus is too thin, overlapping blocks force all those
visits onto one circle, which cannot contain infinitely many of their cyclotomic differences.
-/

@[expose] public section

open Complex Metric Set
open scoped ENat Real

namespace TDCSG.CriticalRadius

open CosetWalk

private theorem encard_le_two_mul_of_injOn_centers {S : Set ℕ} {V : Set ℂ} {v c : ℕ → ℂ}
    (hinj : S.InjOn (fun i ↦ (v i, c i))) (hv : MapsTo v S V)
    (hc : ∀ i, c i ∈ DiskCenter) : S.encard ≤ 2 * V.encard := by
  have hcard : (DiskCenter : Set ℂ).encard = 2 := by
    exact encard_pair (by norm_num [leftCenter, rightCenter])
  calc
    S.encard ≤ (V ×ˢ DiskCenter).encard :=
      encard_le_encard_of_injOn (fun i hi ↦ ⟨hv hi, hc i⟩) hinj
    _ = _ := by rw [encard_prod, hcard, mul_comm]

private theorem exists_mem_block_frameThreshold_le_dist {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (hn : n ≠ 0) (hinj : Function.Injective (fun i ↦ (a i, c i)))
    (hc : ∀ i, c i ∈ DiskCenter)
    (hstep : ∀ i, ∃ m : ℕ, Letter.factor n .a ^ m * (a (i + 1) - a i) = c (i + 1) - c i)
    (s k : ℕ) : ∃ i ∈ Ico s (s + 2 * (k + 2)), frameThreshold n k ≤ dist p (a i) := by
  classical
  by_contra! h
  let W := Finset.Ico s (s + 2 * (k + 2))
  have hW : W.Nonempty := Finset.nonempty_Ico.2 (by omega)
  let r := W.sup' hW (fun i ↦ dist p (a i))
  have hr : r < frameThreshold n k :=
    (Finset.sup'_lt_iff hW).2 fun i hi ↦ h i (Finset.mem_Ico.1 hi)
  have hdist (i : ℕ) (hi : i ∈ (W : Set ℕ)) : dist p (a i) ≤ r :=
    Finset.le_sup' (fun j ↦ dist p (a j)) hi
  let v (i : ℕ) := c i + (p - a i)
  let V := orbit n n r r (v s)
  have hreach (j : ℕ) (hj : s + j ∈ (W : Set ℕ)) : v (s + j) ∈ V := by
    induction j with
    | zero => exact mem_orbit_self n n r r (v s)
    | succ j ih =>
      have hj' : s + j ∈ (W : Set ℕ) := by
        have hbounds := Finset.mem_Ico.1 hj
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      obtain ⟨m, hm⟩ := hstep (s + j)
      change v (s + j + 1) ∈ orbit n n r r (v s)
      rw [← orbit_eq_of_mem (ih hj')]
      exact switch_eval_mem_orbit (hc (s + j)) (hc (s + j + 1))
        (hdist (s + j) hj') (hdist (s + j + 1) hj) hm
  have hv : MapsTo v (W : Set ℕ) V := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.1 hi).1
    exact hreach j hi
  have hinj' : Function.Injective (fun i ↦ (v i, c i)) := by
    intro i j he
    have hcc : c i = c j := congrArg Prod.snd he
    have hvv : c i + (p - a i) = c j + (p - a j) := congrArg Prod.fst he
    exact hinj (Prod.ext (by rw [hcc, add_right_inj, sub_right_inj] at hvv; exact hvv) hcc)
  have hvcard : V.encard ≤ (k + 1 : ℕ) := by
    change (orbit n n r r (v s)).encard ≤ _
    rw [← image_reachableFrames_eq_orbit hn]
    refine (encard_image_le _ _).trans (le_of_not_gt fun hlarge ↦ ?_)
    exact hr.not_ge (frameThreshold_le_of_mem ⟨v s, hlarge⟩)
  have hcard : (W : Set ℕ).encard ≤ 2 * (k + 1 : ℕ) :=
    (encard_le_two_mul_of_injOn_centers hinj'.injOn hv hc).trans (by gcongr)
  rw [encard_coe_eq_coe_finsetCard, Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  have hle : (2 * (k + 2) : ℕ) ≤ 2 * (k + 1) := by exact_mod_cast hcard
  omega

private theorem exists_three_mem_overlapping_annulusWindows {a c : ℕ → ℂ} {P : ℕ → Prop}
    {b : ℕ} (hinj : Function.Injective (fun i ↦ (a i, c i)))
    (hc : ∀ i, c i ∈ DiskCenter) (hblock : ∀ s, ∃ i ∈ Ico s (s + b), P i) (s : ℕ) :
    ∃ x ∈ annulusWindow a P (6 * b) s ∩ annulusWindow a P (6 * b) (s + 1),
      ∃ y ∈ annulusWindow a P (6 * b) s ∩ annulusWindow a P (6 * b) (s + 1),
      ∃ z ∈ annulusWindow a P (6 * b) s ∩ annulusWindow a P (6 * b) (s + 1),
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  let S := {i ∈ Icc (s + 1) (s + 6 * b) | P i}
  let V := annulusWindow a P (6 * b) s ∩ annulusWindow a P (6 * b) (s + 1)
  choose j hj hP using fun i : Fin 5 ↦ hblock (s + 1 + i.1 * b)
  have hj' (i : Fin 5) : j i ∈ S := by
    have hl : i.1 * b ≤ 4 * b := Nat.mul_le_mul_right b (by omega)
    obtain ⟨hleft, hright⟩ := hj i
    exact ⟨⟨by omega, by omega⟩, hP i⟩
  have hjinj : Function.Injective j := by
    have hlt (i i' : Fin 5) (hii' : i < i') : j i < j i' := by
      have hm : (i.1 + 1) * b ≤ i'.1 * b := Nat.mul_le_mul_right b (by exact hii')
      rw [Nat.add_mul, one_mul] at hm
      obtain ⟨_, h₁⟩ := hj i
      obtain ⟨h₂, _⟩ := hj i'
      omega
    exact (show StrictMono j from hlt).injective
  have hS : (5 : ℕ∞) ≤ S.encard :=
    (le_encard_iff_exists_fin_injective _ _).2 ⟨j, hj', hjinj⟩
  have hv : MapsTo a S V := by
    rintro i ⟨⟨hil, hir⟩, hiP⟩
    exact ⟨⟨i, ⟨by omega, hir⟩, hiP, rfl⟩, ⟨i, ⟨hil, by omega⟩, hiP, rfl⟩⟩
  have hV : (3 : ℕ∞) ≤ V.encard := by
    by_contra! h
    have hm : V.encard ≤ 2 := (ENat.lt_add_one_iff' h.ne_top).1 h
    have hle : (5 : ℕ∞) ≤ 4 := calc
      _ ≤ S.encard := hS
      _ ≤ 2 * V.encard := encard_le_two_mul_of_injOn_centers hinj.injOn hv hc
      _ ≤ 2 * 2 := by gcongr
      _ = _ := by decide
    exact (by decide : ¬ (5 : ℕ∞) ≤ 4) hle
  obtain ⟨x, hx, hxin⟩ := (le_encard_iff_exists_fin_injective _ _).1 hV
  exact ⟨x 0, hx 0, x 1, hx 1, x 2, hx 2,
    fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hxin h),
    fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hxin h),
    fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hxin h)⟩

/-- The squared gap from the `k`th frame threshold to the critical radius has a positive
lower bound that is an inverse power of `k + 2`, with exponent depending on the order. -/
theorem one_le_mul_sq_frameThreshold_gap_of_le {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (k : ℕ) {B : ℝ} (hRB : criticalRadius n ≤ B) :
    let R := criticalRadius n
    let f := frameThreshold n k
    let L : ℕ := 6 * (2 * (k + 2))
    let H : ℝ := 2 * L
    1 ≤ 48 * B ^ 2 * (R ^ 2 - f ^ 2) * (6 * H ^ 4) ^ (Nat.totient n / 2 - 1) := by
  intro R f L H
  by_contra! hsmall
  have hn₀ := order_ne_zero_of_nonempty hn
  have hn₃ : 3 ≤ n := by
    by_contra! h
    obtain ⟨r, hr⟩ := hn
    apply not_finite_iff_infinite.2 (mem_infiniteRadii.1 hr)
    apply finite_GG (n₁ := n) (n₂ := n) _ r r
    interval_cases n <;> first | contradiction | decide
  let b : ℕ := 2 * (k + 2)
  have hf : 0 ≤ f := frameThreshold_nonneg hn k
  have hlt : f < R := frameThreshold_lt_criticalRadius hn k
  have hB : 1 ≤ B := (one_lt_criticalRadius hn).le.trans hRB
  have hH : 1 ≤ H := by
    have hL : 1 ≤ L := by dsimp [L]; omega
    change 1 ≤ 2 * (L : ℝ)
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let δ := 2 * (R ^ 2 - f ^ 2)
  have hinner : R ^ 2 - δ < f ^ 2 := by
    have hsquare := pow_lt_pow_left₀ hlt hf (by decide : 2 ≠ 0)
    dsimp only [δ]
    linarith
  have hsmall' : 24 * B ^ 2 * δ * (6 * H ^ 4) ^ (Nat.totient n / 2 - 1) < 1 := by
    rw [show 24 * B ^ 2 * δ = 48 * B ^ 2 * (R ^ 2 - f ^ 2) by dsimp only [δ]; ring]
    exact hsmall
  obtain ⟨p, a₀, c₀, hinf, hc₀, ha₀, hstep₀⟩ := exists_infinite_switch_walk_criticalRadius hn
  obtain ⟨a, c, hinj, hsub, hstep⟩ := exists_injective_switch_walk_in_range hn₀
    hinf hc₀ ha₀ hstep₀
  have hactive (i : ℕ) : c i ∈ DiskCenter ∧ dist p (a i) ≤ R := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    have hjc : c₀ j = c i := congrArg Prod.snd hj
    have hja : a₀ j = a i := congrArg Prod.fst hj
    exact ⟨hjc ▸ hc₀ j, hja ▸ ha₀ j⟩
  have hc (i : ℕ) : c i ∈ DiskCenter := (hactive i).1
  let P (i : ℕ) := f ≤ dist p (a i)
  have hblock (s : ℕ) : ∃ i ∈ Ico s (s + b), P i :=
    exists_mem_block_frameThreshold_le_dist hn₀ hinj hc hstep s k
  have htriples (s : ℕ) := exists_three_mem_overlapping_annulusWindows hinj hc hblock s
  have hsphere (s : ℕ) : ∃ z : ℂ, ∃ t : ℝ, annulusWindow a P L s ⊆ sphere z t := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := htriples s
    refine exists_sphere_of_thin_annulus_of_cyclotomicSize (p := p) hn₃ hB hRB hH ?_ ?_ hsmall'
      hx.1 hy.1 hz.1 hxy hxz hyz
    · rintro _ ⟨i, _, hiP, rfl⟩
      exact ⟨hinner.trans_le (pow_le_pow_left₀ hf hiP 2), (hactive i).2⟩
    · rintro _ ⟨i, hi, _, rfl⟩ _ ⟨j, hj, _, rfl⟩
      exact cyclotomicSize_sub_of_switch hn₀ hc hstep hj.1 hj.2 hi.1 hi.2
  obtain ⟨z, t, hz⟩ := exists_sphere_of_overlapping_windows hsphere htriples
  let A := {u : ℂ | u ∈ cyclotomicField n ∧ IsIntegral ℤ u} ∩ sphere (z - a 0) t
  have hA : A.Finite := finite_cyclotomicIntegers_inter_sphere n (z - a 0) t
  have hC : (DiskCenter : Set ℂ).Finite := (finite_singleton rightCenter).insert leftCenter
  let F (i : ℕ) := (a i - a 0, c i)
  have hF : Function.Injective F := by
    intro i j h
    have hcc : c i = c j := congrArg Prod.snd h
    exact hinj (Prod.ext (sub_left_inj.1 (congrArg Prod.fst h)) hcc)
  have hfin : {i | P i}.Finite := ((hA.prod hC).preimage hF.injOn).subset (by
    intro i hi
    obtain ⟨u, hu, hint, _⟩ := cyclotomicSize_sub_of_switch hn₀ hc hstep
      (s := 0) (L := i) (i := i) (j := 0) (Nat.zero_le _) (by simp) le_rfl (Nat.zero_le _)
    have hfield : a i - a 0 ∈ cyclotomicField n := hu ▸ u.2
    have hint' : IsIntegral ℤ (a i - a 0) :=
      hu ▸ hint.map ((cyclotomicField n).val.restrictScalars ℤ)
    refine ⟨⟨⟨hfield, hint'⟩, ?_⟩, hc i⟩
    change a i - a 0 ∈ sphere (z - a 0) t
    rw [mem_sphere, dist_eq_norm, show a i - a 0 - (z - a 0) = a i - z by ring, ← dist_eq_norm]
    exact mem_sphere.1 (hz i hi))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨i, hi, hiP⟩ := hblock (M + 1)
  have hle : i ≤ M := hM hiP
  exact (Nat.not_succ_le_self M) (hi.1.trans hle)

/-- The squared gap bound with the critical radius plus one as the radius bound. -/
theorem one_le_mul_sq_frameThreshold_gap {n : ℕ} (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    let R := criticalRadius n
    let f := frameThreshold n k
    let B := R + 1
    let L : ℕ := 6 * (2 * (k + 2))
    let H : ℝ := 2 * L
    1 ≤ 48 * B ^ 2 * (R ^ 2 - f ^ 2) * (6 * H ^ 4) ^ (Nat.totient n / 2 - 1) :=
  one_le_mul_sq_frameThreshold_gap_of_le hn k (le_add_of_nonneg_right zero_le_one)

/-- The gap from a frame threshold to the critical radius is bounded below by an inverse
power of its index. The order determines the exponent. -/
theorem inv_pow_mul_le_frameThreshold_gap_of_le {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (k : ℕ) {B : ℝ} (hRB : criticalRadius n ≤ B) :
    let m := Nat.totient n / 2 - 1
    (1 / (96 * B ^ 3 * (6 * 24 ^ 4) ^ m)) / ((k : ℝ) + 2) ^ (4 * m) ≤
      criticalRadius n - frameThreshold n k := by
  intro m
  let R := criticalRadius n
  let f := frameThreshold n k
  have hB : 1 ≤ B := (one_lt_criticalRadius hn).le.trans hRB
  have hf : f ≤ R := (frameThreshold_lt_criticalRadius hn k).le
  have h := one_le_mul_sq_frameThreshold_gap_of_le hn k hRB
  dsimp only at h
  push_cast at h
  rw [div_div, div_le_iff₀ (by positivity)]
  change 1 ≤ (R - f) * _
  refine h.trans ?_
  have haux : 6 * (2 * (6 * (2 * ((k : ℝ) + 2)))) ^ 4 =
      (6 * 24 ^ 4) * (k + 2 : ℝ) ^ 4 := by ring
  rw [haux, mul_pow, pow_mul, sq_sub_sq]
  calc
    _ ≤ 48 * B ^ 2 * ((2 * B) * (R - f)) *
        ((6 * 24 ^ 4) ^ m * (((k : ℝ) + 2) ^ 4) ^ m) := by
      have hfr := sub_nonneg.2 hf
      gcongr
      linarith
    _ = _ := by ring

end TDCSG.CriticalRadius

end
