/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.SeparatedMasksRank
public import TDCSG.Tensor.Cut
public import TDCSG.Supercritical.FiveEndpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Separated crossing masks in one disk orbit
-/

@[expose] public section

open Metric Set Real
open TDCSG.Supercritical

namespace TDCSG.Tensor.CrossingPower.SeparatedMasks

open Laminar (Recovery)
open Laminar.CrossingExample (reading)

noncomputable section

/-- A word in the crossing menu is attained by a single affine half-plane cut. -/
def Realizable {n : ℕ} (z : Fin n × Site → ℂ) (v : Word n) : Prop :=
  ∃ θ h, above z θ h = mask v

/-- The exact shared affine cuts within the two-choice mask menu are the prefix words. -/
def ExactMenu {n : ℕ} (z : Fin n × Site → ℂ) : Prop :=
  ∀ v, Realizable z v ↔ ∃ k : Fin (n + 1), v = prefixWord k

private def anchor {n : ℕ} (z : Fin n × Site → ℂ) (i : Fin n) : ℂ :=
  z (i, (false, false)) - z (i, (false, true))

private def detector {n : ℕ} (z : Fin n × Site → ℂ) (i : Fin n) : ℂ :=
  z (i, (true, true)) - z (i, (true, false))

/-- The signed determinant of two planar vectors. -/
def planarDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private def linearReading (m : ℝ) (z : ℂ) : ℝ := m * z.re + z.im

open Classical in
private def signedReading {n : ℕ} (k : Fin (n + 1)) (p : Fin n × Site) (z : ℂ) : ℝ :=
  if p ∈ mask (prefixWord k) then linearReading ((k.val : ℝ) + 1 / 2) z
  else -linearReading ((k.val : ℝ) + 1 / 2) z

private structure OrderedPlacement {n : ℕ} (z : Fin n × Site → ℂ) : Prop where
  injective : Function.Injective z
  order : ∀ i j, i < j → planarDet (detector z i) (detector z j) < 0
  comparedAnchor : ∀ i j, 0 < planarDet (detector z i) (anchor z j)
  signs : ∀ k p, 0 < signedReading k p (z p)

private theorem proj_sub (θ : ℝ) (x y : ℂ) :
    proj θ (x - y) = proj θ x - proj θ y := by
  simp [proj, sub_mul]
  ring

/-- The planar determinant relation after projecting all vectors on one normal. -/
theorem planarDet_proj (θ : ℝ) (a b c : ℂ) :
    planarDet a c * proj θ b = planarDet b c * proj θ a + planarDet a b * proj θ c := by
  unfold planarDet proj
  ring

private theorem is_prefix_of_antitone {n : ℕ} (v : Word n)
    (hv : ∀ i j, i < j → v j = true → v i = true) :
    ∃ k : Fin (n + 1), v = prefixWord k := by
  classical
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = false
  by_cases hf : F.Nonempty
  · let j := F.min' hf
    have hj : v j = false := (Finset.mem_filter.mp (F.min'_mem hf)).2
    refine ⟨j.castSucc, funext fun i ↦ ?_⟩
    change v i = decide (i < j)
    by_cases h : i < j
    · have hvi : v i = true := by
        cases hvi : v i
        · exact (not_le_of_gt h (F.min'_le _ (by simp [F, hvi]))).elim
        · rfl
      simp [h, hvi]
    · have hvi : v i = false := by
        cases hvi : v i
        · rfl
        · rcases eq_or_lt_of_le (le_of_not_gt h) with e | e
          · exact (by simp_all)
          · exact (by simpa [hj] using hv j i e hvi)
      simp [h, hvi]
  · refine ⟨Fin.last n, funext fun i ↦ ?_⟩
    have hvi : v i = true := by
      cases hvi : v i
      · exact (hf ⟨i, by simp [F, hvi]⟩).elim
      · rfl
    simpa [prefixWord, i.isLt] using hvi

private theorem OrderedPlacement.only_prefix {n : ℕ} {z : Fin n × Site → ℂ}
    (hz : OrderedPlacement z) (v : Word n) (h : Realizable z v) :
    ∃ k : Fin (n + 1), v = prefixWord k := by
  obtain ⟨θ, t, he⟩ := h
  have gap (p q : Fin n × Site) (hp : p ∈ mask v) (hq : q ∉ mask v) :
      0 < proj θ (z p - z q) := by
    rw [← he] at hp hq
    change t < proj θ (z p) at hp
    change ¬t < proj θ (z q) at hq
    rw [proj_sub]
    exact sub_pos.mpr ((le_of_not_gt hq).trans_lt hp)
  have ha (i : Fin n) : 0 < proj θ (anchor z i) := by
    apply gap <;> simp [mask, copyCut, Laminar.CrossingExample.cut]
  have ht (j : Fin n) (hj : v j = true) : 0 < proj θ (detector z j) := by
    apply gap <;> simp [mask, copyCut, Laminar.CrossingExample.cut, hj]
  have hf (i : Fin n) (hi : v i = false) : proj θ (detector z i) < 0 := by
    have hh := gap (i, (true, false)) (i, (true, true))
      (by simp [mask, copyCut, Laminar.CrossingExample.cut, hi])
      (by simp [mask, copyCut, Laminar.CrossingExample.cut, hi])
    rw [proj_sub] at hh
    simpa [detector, proj_sub, sub_neg] using hh
  apply is_prefix_of_antitone v
  intro i j hij hj
  cases hi : v i
  · have hl := mul_pos (hz.comparedAnchor i i) (ht j hj)
    have hr := add_neg (mul_neg_of_pos_of_neg (hz.comparedAnchor j i) (hf i hi))
      (mul_neg_of_neg_of_pos (hz.order i j hij) (ha i))
    rw [← planarDet_proj] at hr
    exact (not_lt_of_gt hl hr).elim
  · rfl

private theorem linearReading_eq_proj (m : ℝ) (z : ℂ) :
    proj (π / 2 - arctan m) z = linearReading m z / √(1 + m ^ 2) := by
  rw [proj, cos_pi_div_two_sub, sin_pi_div_two_sub, sin_arctan, cos_arctan, linearReading]
  ring

private theorem OrderedPlacement.exactMenu {n : ℕ} {z : Fin n × Site → ℂ}
    (hz : OrderedPlacement z) : ExactMenu z := by
  intro v
  refine ⟨hz.only_prefix _, ?_⟩
  rintro ⟨k, rfl⟩
  refine ⟨π / 2 - arctan ((k.val : ℝ) + 1 / 2), 0, ?_⟩
  ext p
  change 0 < proj _ (z p) ↔ p ∈ mask (prefixWord k)
  rw [linearReading_eq_proj]
  have hd : 0 < √(1 + ((k.val : ℝ) + 1 / 2) ^ 2) := by positivity
  rw [lt_div_iff₀ hd, zero_mul]
  have hp := hz.signs k p
  by_cases h : p ∈ mask (prefixWord k)
  · simpa [signedReading, h] using hp
  · simp [signedReading, h] at hp
    simp [h, hp.not_gt]

private theorem isOpen_forall_fin {P : Type*} [TopologicalSpace P]
    {I : Type*} [Finite I] (f : I → P → Prop) (hf : ∀ i, IsOpen {x | f i x}) :
    IsOpen {x | ∀ i, f i x} := by
  simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite hf

private theorem isOpen_orderedPlacement (n : ℕ) :
    IsOpen {z : Fin n × Site → ℂ | OrderedPlacement z} := by
  have hinj : IsOpen {z : Fin n × Site → ℂ | Function.Injective z} := by
    have he : {z : Fin n × Site → ℂ | Function.Injective z} =
        {z | ∀ p q, p ≠ q → z p ≠ z q} := by
      ext z
      exact ⟨fun h p q hpq he ↦ hpq (h he),
        fun h p q hpq ↦ Classical.byContradiction fun he ↦ h p q he hpq⟩
    rw [he]
    apply isOpen_forall_fin
    intro p
    apply isOpen_forall_fin
    intro q
    by_cases h : p ≠ q
    · convert isOpen_ne_fun (f := fun z : Fin n × Site → ℂ ↦ z p)
        (g := fun z ↦ z q) (continuous_apply p) (continuous_apply q) using 1
      ext z
      exact ⟨fun hz ↦ hz h, fun hz _ ↦ hz⟩
    · simp [h]
  have hord : IsOpen {z : Fin n × Site → ℂ |
      ∀ i j, i < j → planarDet (detector z i) (detector z j) < 0} := by
    apply isOpen_forall_fin
    intro i
    apply isOpen_forall_fin
    intro j
    by_cases h : i < j
    · simp only [h, true_implies]
      apply isOpen_lt _ continuous_const
      unfold planarDet detector
      fun_prop
    · simp [h]
  have hcomp : IsOpen {z : Fin n × Site → ℂ |
      ∀ i j, 0 < planarDet (detector z i) (anchor z j)} := by
    apply isOpen_forall_fin
    intro i
    apply isOpen_forall_fin
    intro j
    apply isOpen_lt continuous_const
    unfold planarDet detector anchor
    fun_prop
  have hsign : IsOpen {z : Fin n × Site → ℂ | ∀ k p, 0 < signedReading k p (z p)} := by
    apply isOpen_forall_fin
    intro k
    apply isOpen_forall_fin
    intro p
    apply isOpen_lt continuous_const
    by_cases h : p ∈ mask (prefixWord k) <;>
      simp only [signedReading, h, ite_true, ite_false] <;> unfold linearReading <;> fun_prop
  have he :
      {z : Fin n × Site → ℂ | OrderedPlacement z} =
        {z | Function.Injective z} ∩
        ({z | ∀ i j, i < j → planarDet (detector z i) (detector z j) < 0} ∩
        ({z | ∀ i j, 0 < planarDet (detector z i) (anchor z j)} ∩
        {z | ∀ k p, 0 < signedReading k p (z p)})) := by
    ext z
    exact ⟨fun h ↦ ⟨h.injective, h.order, h.comparedAnchor, h.signs⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩
  rw [he]
  exact hinj.inter (hord.inter (hcomp.inter hsign))

private def sizeAt {n : ℕ} (i : Fin n) : ℝ := i.val + 1

private theorem sizeAt_pos {n : ℕ} (i : Fin n) : 0 < sizeAt i := by unfold sizeAt; positivity

private theorem sizeAt_injective {n : ℕ} : Function.Injective (@sizeAt n) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (add_right_cancel h : (i.val : ℝ) = j.val)

private def template {n : ℕ} (s : ℝ) : Fin n × Site → ℂ
  | (i, (false, false)) => ⟨0, s * sizeAt i⟩
  | (i, (false, true)) => ⟨0, -(s * sizeAt i)⟩
  | (i, (true, false)) => ⟨-(s * sizeAt i), s * sizeAt i ^ 2⟩
  | (i, (true, true)) => ⟨s * sizeAt i, -(s * sizeAt i ^ 2)⟩

private theorem template_injective {n : ℕ} {s : ℝ} (hs : 0 < s) :
    Function.Injective (@template n s) := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have hp := mul_pos hs (sizeAt_pos i)
  have hq := mul_pos hs (sizeAt_pos j)
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [template] at hr hi <;>
    first
    | exfalso; linarith
    | congr 1; exact sizeAt_injective (mul_left_cancel₀ hs.ne' (by linarith))

private theorem template_ordered {n : ℕ} {s : ℝ} (hs : 0 < s) :
    OrderedPlacement (@template n s) := by
  have detAnchor (i j : Fin n) :
      planarDet (detector (template s) i) (anchor (template s) j) =
        (2 * s * sizeAt i) * (2 * s * sizeAt j) := by
    simp only [planarDet, detector, anchor, template, Complex.sub_re, Complex.sub_im]
    ring
  refine ⟨template_injective hs, fun i j hij ↦ ?_, fun i j ↦ ?_, fun k p ↦ ?_⟩
  · have hsize : sizeAt i < sizeAt j := by
      unfold sizeAt
      exact add_lt_add_left (by exact_mod_cast hij) 1
    have he : planarDet (detector (template s) i) (detector (template s) j) =
        (2 * s * sizeAt i) * (2 * s * sizeAt j) * (sizeAt i - sizeAt j) := by
      simp only [planarDet, detector, template, Complex.sub_re, Complex.sub_im]
      ring
    rw [he]
    have := sizeAt_pos i
    have := sizeAt_pos j
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsize)
  · rw [detAnchor]
    have := sizeAt_pos i
    have := sizeAt_pos j
    positivity
  · obtain ⟨i, b, c⟩ := p
    have hp := mul_pos hs (sizeAt_pos i)
    have hlt : i.val < k.val → 0 < (k.val : ℝ) + 1 / 2 - sizeAt i := by
      intro h
      have hh : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
      unfold sizeAt
      linarith
    have hge : ¬i.val < k.val → 0 < sizeAt i - ((k.val : ℝ) + 1 / 2) := by
      intro h
      have hh : (k.val : ℝ) ≤ i.val := by exact_mod_cast Nat.le_of_not_gt h
      unfold sizeAt
      linarith
    have htrue : linearReading ((k.val : ℝ) + 1 / 2) (template s (i, (true, true))) =
        (s * sizeAt i) * ((k.val : ℝ) + 1 / 2 - sizeAt i) := by
      unfold linearReading template
      ring
    have hfalse : linearReading ((k.val : ℝ) + 1 / 2) (template s (i, (true, false))) =
        (s * sizeAt i) * (sizeAt i - ((k.val : ℝ) + 1 / 2)) := by
      unfold linearReading template
      ring
    cases b <;> cases c
    · simpa [signedReading, mask, copyCut, Laminar.CrossingExample.cut, linearReading,
        template] using hp
    · simpa [signedReading, mask, copyCut, Laminar.CrossingExample.cut, linearReading,
        template] using hp
    · by_cases h : i.val < k.val
      · have hn : 0 < -linearReading ((k.val : ℝ) + 1 / 2)
            (template s (i, (true, false))) := by
          rw [hfalse, ← mul_neg, neg_sub]
          exact mul_pos hp (hlt h)
        simpa [signedReading, mask, copyCut, Laminar.CrossingExample.cut, prefixWord, h] using hn
      · have hpos := mul_pos hp (hge h)
        rw [← hfalse] at hpos
        simpa [signedReading, mask, copyCut, Laminar.CrossingExample.cut, prefixWord, h] using hpos
    · by_cases h : i.val < k.val
      · have hpos := mul_pos hp (hlt h)
        rw [← htrue] at hpos
        simpa [signedReading, mask, copyCut, Laminar.CrossingExample.cut, prefixWord, h] using hpos
      · have hn : 0 < -linearReading ((k.val : ℝ) + 1 / 2)
            (template s (i, (true, true))) := by
          rw [htrue, ← mul_neg, neg_sub]
          exact mul_pos hp (hge h)
        simpa [signedReading, mask, copyCut, Laminar.CrossingExample.cut, prefixWord, h] using hn

private theorem template_small (n : ℕ) :
    let s : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 2)
    ∀ p : Fin n × Site, ‖template s p‖ ≤ 1 := by
  dsimp only
  set s : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 2)
  rintro ⟨i, a, b⟩
  have hs : 0 < s := by positivity
  have hi : sizeAt i ≤ (n : ℝ) + 1 := by
    exact add_le_add_left (by exact_mod_cast i.isLt.le) 1
  have hu : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp := sizeAt_pos i
  have hb : s * sizeAt i + s * sizeAt i ^ 2 ≤ 1 := by
    have h : sizeAt i + sizeAt i ^ 2 ≤ 2 * ((n : ℝ) + 1)^2 := by
      have h₁ := pow_le_pow_left₀ hp.le hi 2
      have h₂ : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    rw [← mul_add, show s * (sizeAt i + sizeAt i ^ 2) =
      (sizeAt i + sizeAt i ^ 2) / (2 * ((n : ℝ) + 1) ^ 2) by
        rw [show s = 1 / (2 * ((n : ℝ) + 1) ^ 2) from rfl, one_div_mul_eq_div]]
    exact (div_le_one (by positivity)).mpr h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  cases a <;> cases b <;>
    simp [template, abs_of_nonneg (mul_nonneg hs.le hp.le),
      abs_of_nonneg (show 0 ≤ s * sizeAt i ^ 2 by positivity)] <;>
    linarith [show 0 ≤ s * sizeAt i ^ 2 by positivity]

/-- An open neighborhood of a configuration in the closed union intersects the product
of any orbit dense in that union. The orbit element can be selected separately at each site. -/
theorem exists_orbit_placement {F : Type*} {m n : ℕ} {r : ℝ} {seed : ℂ}
    (hd : DenseOrbit m n r seed) {U : Set (F → ℂ)} (hU : IsOpen U)
    {z : F → ℂ} (hz : z ∈ U) (hregion : ∀ p, z p ∈ closedUnion r) :
    ∃ w ∈ U, ∀ p, w p ∈ orbit m n r r seed := by
  let O := orbit m n r r seed
  have hc : z ∈ closure (Set.univ.pi fun _ ↦ O) := by
    rw [closure_pi_set]
    exact fun p _ ↦ hd (hregion p)
  obtain ⟨w, hwU, hwO⟩ := (mem_closure_iff.mp hc) U hU hz
  exact ⟨w, hwU, fun p ↦ hwO p (Set.mem_univ p)⟩

/-- In every closed fivefold necklace orbit and for every copy count there is an injective
placement whose shared affine cuts in the crossing menu are exactly the prefix masks. -/
theorem exists_orbit_menu (n : ℕ) (seed : ℂ)
    (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin n × Site → ℂ, Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧ ExactMenu z := by
  let s : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 2)
  have htpl : OrderedPlacement (@template n s) := template_ordered (by positivity)
  have hregion (p : Fin n × Site) : template s p ∈ closedUnion (necklaceRadius 5) := by
    left
    change dist (template s p) leftCenter ≤ necklaceRadius 5
    have hbound := template_small n p
    have hdist := dist_triangle (template s p) 0 leftCenter
    have hl : dist (0 : ℂ) leftCenter = 1 := by simp [leftCenter, dist_eq_norm]
    rw [dist_zero_right, hl] at hdist
    linarith [two_lt_necklaceRadius_five]
  obtain ⟨z, hz, hO⟩ := exists_orbit_placement (allDense_necklaceRadius_five.2 seed hs)
    (isOpen_orderedPlacement n) htpl hregion
  exact ⟨z, hz.injective, hO, hz.exactMenu⟩

/-- The exact menu contains one word per prefix length. -/
theorem ExactMenu.card {n : ℕ} {z : Fin n × Site → ℂ} (hz : ExactMenu z) :
    Nat.card {v : Word n // Realizable z v} = n + 1 := by
  let f (k : Fin (n + 1)) : {v : Word n // Realizable z v} :=
    ⟨prefixWord k, (hz _).mpr ⟨k, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ prefixWord_injective n (congrArg Subtype.val h),
      fun ⟨v, hv⟩ ↦ by
        obtain ⟨k, rfl⟩ := (hz _).mp hv
        exact ⟨k, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- The sharp raw fraction when only affine cuts on the specified crossing menu are used. -/
theorem ExactMenu.raw_iff {n : ℕ} {z : Fin n × Site → ℂ} (hz : ExactMenu z) (ρ : ℝ) :
    (∃ w : Word n, ∀ v : Word n, Realizable z v →
      ρ * reading (target n) (mask v) ≤ reading (term w) (mask v)) ↔
      ρ ≤ ((4 : ℝ) ^ ((n + 1) / 2))⁻¹ := by
  rw [← prefix_raw_iff n ρ]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun k ↦ hw _ ((hz _).mpr ⟨k, rfl⟩)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun v hv ↦ ?_⟩
    obtain ⟨k, rfl⟩ := (hz _).mp hv
    exact hw k

/-- Normalized recovery across all realized masks in the specified crossing menu. -/
theorem ExactMenu.recovery_iff {n : ℕ} {z : Fin n × Site → ℂ} (hz : ExactMenu z) (ρ : ℝ) :
    Recovery (target n) term (fun v : {v // Realizable z v} ↦ mask v.val) ρ ↔
      ρ ≤ if n % 2 = 0 then 1 else 1 / 2 := by
  classical
  rw [← prefix_recovery_iff n ρ]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun k ↦ hw ⟨_, (hz _).mpr ⟨k, rfl⟩⟩⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := (hz _).mp hv
    exact hw k

end

end TDCSG.Tensor.CrossingPower.SeparatedMasks
