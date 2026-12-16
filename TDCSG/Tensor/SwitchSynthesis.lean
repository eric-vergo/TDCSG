/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutDiscrepancyGeometry
public import TDCSG.Walls.SwitchTable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Stable affine menus and fivefold sensors for double occurrence walks -/

@[expose] public noncomputable section

open Set TDCSG.Five TDCSG.Supercritical TDCSG.Walls.SwitchTable

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {m : ℕ} {r : ℝ} {E : Set ℂ} {T : Fin (2 * m) → Word m}

/-- The table enumerates the exact partition menu on an open set. Its rows admit
fixed strict witnesses throughout, even when several rows give the same partition. -/
def StableTable (z : Fin m × Site → ℂ) (T : Fin (2 * m) → Word m) : Prop :=
  ∃ U : Set (Fin m × Site → ℂ), IsOpen U ∧ z ∈ U ∧
    (∀ y ∈ U, Function.Injective y ∧ ∀ v, Realizable y v ↔ ∃ i, v = T i) ∧
    ∀ i, ∃ θ b, ∀ y ∈ U, StrictCut y θ 0 (T i) b

/-- Group each pair of opposite points by switch position. Reverse the labels
of the second pair in copies with initial bit one. -/
def antipodal (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) (p : Fin (2 * m) → ℂ)
    (x : Fin m × Site) : ℂ :=
  if x.2.2 = (x.2.1 && v x.1) then p (e (x.1, x.2.1)) else -p (e (x.1, x.2.1))

open Real Filter Topology

private theorem threshold {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f) (k : Fin n) :
    ∃ t : ℝ, ∀ i, (i < k → f i < t) ∧ (k ≤ i → t < f i) := by
  by_cases hk : 0 < k.val
  · let l : Fin n := ⟨k.val - 1, by omega⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (hf (show l < k from by change k.val - 1 < k.val; omega))
    exact ⟨t, fun i ↦ ⟨fun hi ↦ lt_of_le_of_lt (hf.monotone
      (show i ≤ l from by change i.val ≤ k.val - 1; omega)) ht,
      fun hi ↦ ht'.trans_le (hf.monotone hi)⟩⟩
  · exact ⟨f k - 1, fun i ↦ ⟨fun hi ↦ by omega,
      fun hi ↦ lt_of_lt_of_le (by linarith) (hf.monotone hi)⟩⟩

private theorem separating_angle {p : Fin (2 * m) → ℂ} (hp : ∀ i, 0 < (p i).re)
    (hs : StrictMono fun i ↦ (p i).im / (p i).re) (k : Fin (2 * m)) :
    ∃ θ, ∀ i, (i < k → proj θ (p i) < 0) ∧ (k ≤ i → 0 < proj θ (p i)) := by
  obtain ⟨t, ht⟩ := threshold hs k
  let θ := π / 2 - arctan (-t)
  refine ⟨θ, fun i ↦ ?_⟩
  have h : proj θ (p i) = ((p i).im - t * (p i).re) / √(1 + (-t) ^ 2) := by
    unfold θ
    rw [proj, cos_pi_div_two_sub, sin_pi_div_two_sub, sin_arctan, cos_arctan]
    ring
  have hd : 0 < √(1 + (-t) ^ 2) := by positivity
  rw [h, div_lt_iff₀ hd, div_pos_iff_of_pos_right hd, zero_mul, sub_neg, sub_pos]
  exact ⟨fun hi ↦ (div_lt_iff₀ (hp i)).mp ((ht i).1 hi),
    fun hi ↦ (lt_div_iff₀ (hp i)).mp ((ht i).2 hi)⟩

private theorem side_bit :
    ∀ a c v b d : Bool, c = ((a && ((v ^^ b) ^^ d)) ^^ b) ↔
      (c = (a && v) ↔ (if a then d else b) = false) := by decide

private theorem strict_antipodal (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    {p : Fin (2 * m) → ℂ} (hp : ∀ i, 0 < (p i).re)
    (hs : StrictMono fun i ↦ (p i).im / (p i).re) (k : Fin (2 * m)) :
    ∃ θ b, StrictCut (antipodal e v p) θ 0 (walk e v k.val) b := by
  obtain ⟨θ, hθ⟩ := separating_angle hp hs k
  refine ⟨θ, fun j ↦ decide (e (j, false) < k), ?_⟩
  rintro ⟨j, a, c⟩
  have hsides : (if a then decide ((e (j, true)).val < k.val) else
      decide ((e (j, false)).val < k.val)) = false ↔ k ≤ e (j, a) := by
    cases a <;> simp
  have hneg (z : ℂ) : proj θ (-z) = -proj θ z := by simp [proj]; ring
  simp only [mem_oriented, walk, Fin.lt_def, side_bit, hsides, antipodal]
  by_cases hc : c = (a && v j)
  · simpa [hc] using And.symm (hθ (e (j, a)))
  · simpa [hc, hneg] using hθ (e (j, a))

private theorem antipodal_injective (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    {p : Fin (2 * m) → ℂ} (hp : ∀ i, 0 < (p i).re)
    (hs : StrictMono fun i ↦ (p i).im / (p i).re) :
    Function.Injective (antipodal e v p) := by
  have hinj : Function.Injective p := fun _ _ h ↦ hs.injective (by rw [h])
  rintro ⟨i, a, c⟩ ⟨j, b, d⟩ he
  have hn (x y : Fin m × Bool) (h : p (e x) = -p (e y)) : False := by
    have ht := hp (e x)
    rw [h, Complex.neg_re] at ht
    exact (hp (e y)).not_gt (neg_pos.mp ht)
  simp only [antipodal] at he
  split_ifs at he with hc hd
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective (hinj he))
    rw [hc, hd]
  · exact (hn _ _ he).elim
  · exact (hn _ _ he.symm).elim
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective (hinj (neg_injective he)))
    congr 2
    exact (show ∀ u x y : Bool, x ≠ u → y ≠ u → x = y by decide) _ _ _ hc (by assumption)

private theorem eventually_inj {z : Fin m × Site → ℂ} (hz : Function.Injective z) :
    ∀ᶠ y in 𝓝 z, Function.Injective y := by
  change ∀ᶠ y in 𝓝 z, ∀ i j, y i = y j → i = j
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, imp_false]
    exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds
      (x := z) (mt (@hz i j) h)

private theorem eventually_strict {z : Fin m × Site → ℂ} {v b : Word m} {θ : ℝ}
    (hz : StrictCut z θ 0 v b) : ∀ᶠ y in 𝓝 z, StrictCut y θ 0 v b := by
  unfold StrictCut
  refine eventually_all.mpr fun i ↦ ?_
  have hc : ContinuousAt (fun y : Fin m × Site → ℂ ↦ proj θ (y i)) z := by
    unfold proj
    fun_prop
  by_cases hi : i ∈ oriented v b
  · simpa [hi] using continuousAt_const.eventually_lt hc ((hz i).1 hi)
  · simpa [hi] using hc.eventually_lt continuousAt_const ((hz i).2 hi)

private def switchSlope (z : Fin m × Site → ℂ) (v : Word m) (x : Fin m × Bool) :=
  (switchVector z v x).im / (switchVector z v x).re

private theorem eventually_order {z : Fin m × Site → ℂ} (v : Word m)
    (e : Fin m × Bool ≃ Fin (2 * m)) (hz : ∀ x, 0 < (switchVector z v x).re)
    (hs : StrictMono (switchSlope z v ∘ e.symm)) :
    ∀ᶠ y in 𝓝 z, (∀ x, 0 < (switchVector y v x).re) ∧
      StrictMono (switchSlope y v ∘ e.symm) := by
  have hc (x) : ContinuousAt (fun y ↦ switchVector y v x) z := by
    unfold switchVector
    fun_prop
  have hd (i) : ContinuousAt (fun y ↦ switchSlope y v (e.symm i)) z :=
    (Complex.continuous_im.continuousAt.comp (hc _)).div
      (Complex.continuous_re.continuousAt.comp (hc _)) (hz _).ne'
  refine Eventually.and (eventually_all.mpr fun x ↦ ?_) ?_
  · exact continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp (hc x)) (hz x)
  · change ∀ᶠ y in 𝓝 z, ∀ i j, i < j → switchSlope y v (e.symm i) < switchSlope y v (e.symm j)
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : i < j
    · simpa [h] using (hd i).eventually_lt (hd j) (hs h)
    · simp [h]

/-- Opposite pairs in the right half-plane, in strict slope order, suffice.
The open neighborhood allows independent motion of every endpoint. -/
theorem stable_antipodal (hm : 0 < m) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    {p : Fin (2 * m) → ℂ} (hp : ∀ i, 0 < (p i).re)
    (hs : StrictMono fun i ↦ (p i).im / (p i).re) :
    StableTable (antipodal e v p) (fun i ↦ walk e v i.val) := by
  let z := antipodal e v p
  have hv (x) : switchVector z v x = p (e x) - -p (e x) := by
    simp [switchVector, z, antipodal, -Bool.not_and]
  have hz (x) : 0 < (switchVector z v x).re := by
    rw [hv, Complex.sub_re, Complex.neg_re]
    linarith [hp (e x)]
  have hsl : StrictMono (switchSlope z v ∘ e.symm) := by
    have h (i) : switchSlope z v (e.symm i) = (p i).im / (p i).re := by
      rw [switchSlope, hv, e.apply_symm_apply, Complex.sub_re, Complex.neg_re, Complex.sub_im,
        Complex.neg_im, sub_neg_eq_add, sub_neg_eq_add, ← two_mul, ← two_mul]
      exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
    simpa only [Function.comp_def, h] using hs
  choose θ b hb using strict_antipodal e v hp hs
  have h := ((eventually_inj (antipodal_injective e v hp hs)).and
    (eventually_order v e hz hsl)).and
    (eventually_all.mpr fun k ↦ eventually_strict (hb k))
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp h
  refine ⟨U, ho, hu, fun y hy ↦ ?_, fun k ↦ ⟨θ k, b k, fun _ hy ↦ (hU hy).2 k⟩⟩
  obtain ⟨⟨hi, hd, hm'⟩, ht⟩ := hU hy
  refine ⟨hi, fun w ↦ ⟨realizable_mem_walk hm v e hd hm'.monotone w, ?_⟩⟩
  rintro ⟨k, rfl⟩
  exact ⟨_, _, _, (ht k).above_eq⟩

/-- Every prescribed necklace orbit realizes the whole walk, including walks with
repeated rows. The starting word changes endpoint labels within the pairs. -/
theorem exists_orbit_walk (hm : 0 < m) (seed : ℂ) (hseed : seed ∈ closedUnion (necklaceRadius 5))
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∃ z : Fin m × Site → ℂ,
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableTable z (fun i ↦ walk e v i.val) := by
  let s : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hs : 0 < s := by unfold s; positivity
  let p (i : Fin (2 * m)) : ℂ := ⟨s, i.val * s⟩
  have hsl : StrictMono fun i ↦ (p i).im / (p i).re := by
    intro i j hij
    simpa [p, hs.ne'] using hij
  have hp (i) : ‖p i‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [p, abs_of_pos hs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le)]
    rw [← one_add_mul, show s = 1 / (2 * (m : ℝ) + 1) from rfl, ← mul_div_assoc,
      mul_one, div_le_one (by positivity)]
    have : (i.val : ℝ) ≤ 2 * m := by exact_mod_cast i.isLt.le
    linarith
  obtain ⟨U, hU, hz, hmenu, hcut⟩ := stable_antipodal hm e v (fun _ ↦ hs) hsl
  have hregion (x) : antipodal e v p x ∈ closedUnion (necklaceRadius 5) := by
    have hb : ‖antipodal e v p x‖ ≤ 1 := by
      unfold antipodal
      split
      · exact hp _
      · rw [norm_neg]
        exact hp _
    left
    change dist (antipodal e v p x) leftCenter ≤ necklaceRadius 5
    have ht := dist_triangle (antipodal e v p x) 0 leftCenter
    rw [dist_zero_right, show dist (0 : ℂ) leftCenter = 1 by simp [leftCenter, dist_eq_norm]] at ht
    linarith [two_lt_necklaceRadius_five]
  obtain ⟨z, hy, ho⟩ := SeparatedMasks.exists_orbit_placement
    (allDense_necklaceRadius_five.2 seed hseed) hU hz hregion
  exact ⟨z, ho, U, hU, hy, hmenu, hcut⟩

variable {z : Fin m × Site → ℂ}

/-- Read the pointwise guarantees from a stable menu. -/
theorem StableTable.at_center (h : StableTable z T) :
    Function.Injective z ∧ ∀ v, Realizable z v ↔ ∃ i, v = T i := by
  obtain ⟨_, _, hz, hmenu, _⟩ := h
  exact hmenu _ hz

/-- A table of plane cuts carries no specified traversal order. -/
theorem StableTable.perm (h : StableTable z T) (σ : Equiv.Perm (Fin (2 * m))) :
    StableTable z (T ∘ σ) := by
  obtain ⟨U, hU, hz, hmenu, hcut⟩ := h
  refine ⟨U, hU, hz, fun y hy ↦ ⟨(hmenu _ hy).1, fun v ↦ ?_⟩, fun i ↦ hcut (σ i)⟩
  rw [(hmenu _ hy).2]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩⟩

/-- Even containment of all distinct rows in one planar menu forces a switch order. -/
theorem exists_walk_perm (hm : 0 < m) (hi : Function.Injective T)
    (hz : ∀ i, Realizable z (T i)) :
    ∃ (σ : Equiv.Perm (Fin (2 * m))) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
      ∀ i, T (σ i) = walk e v i.val := by
  obtain ⟨e, v, hw⟩ := exists_covering_walk hm z
  choose f hf using fun i ↦ hw (T i) (hz i)
  have hi' : Function.Injective f := fun i j h ↦ hi (by rw [hf i, hf j, h])
  let σ := Equiv.ofBijective f ⟨hi', Finite.surjective_of_injective hi'⟩
  refine ⟨σ.symm, e, v, fun i ↦ ?_⟩
  rw [hf, show f (σ.symm i) = i from σ.apply_symm_apply _]

/-- Exact equivalence for distinct rows. The sensor packets have a cyclic order,
so the sensor side allows a choice of enumeration of the given affine menu. -/
theorem installed_perm_iff (hr : necklaceRadius 5 ≤ r) (hm : 0 < m)
    (hE : ¬ RelativelyDense E) (hi : Function.Injective T)
    (seed : ℂ) (hseed : seed ∈ closedUnion (necklaceRadius 5)) :
    (∃ σ : Equiv.Perm (Fin (2 * m)), ∃ u v, Installed r E u v (T ∘ σ)) ↔
      ∃ z : Fin m × Site → ℂ,
        (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧ StableTable z T := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨e, v, he⟩ := (installed_iff hr hm hE (hi.comp σ.injective)).mp h
    obtain ⟨z, hz, ht⟩ := exists_orbit_walk hm seed hseed e v
    rw [← show T ∘ σ = fun i ↦ walk e v i.val from funext he] at ht
    exact ⟨z, hz, by simpa [Function.comp_def] using ht.perm σ.symm⟩
  · rintro ⟨z, -, ht⟩
    obtain ⟨σ, e, v, he⟩ := exists_walk_perm hm hi fun i ↦
      (ht.at_center.2 _).mpr ⟨i, rfl⟩
    exact ⟨σ, (installed_iff hr hm hE (hi.comp σ.injective)).mpr ⟨e, v, he⟩⟩

/-- The same labelled walk has a stable plane menu and distinct surviving sensors.
The latter use the starting word as their fixed column mask. -/
theorem common_walk (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) (hE : ¬ RelativelyDense E)
    (seed : ℂ) (hseed : seed ∈ closedUnion (necklaceRadius 5))
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∃ (z : Fin m × Site → ℂ) (a : Fin m → Label),
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableTable z (fun i ↦ walk e v i.val) ∧
      (∀ j, Label.weight (a j) = 0) ∧ Function.Injective (Label.internal ∘ a) ∧
      Installed r E (Label.internal ∘ a) v (fun i ↦ walk e v i.val) := by
  obtain ⟨z, ho, ht⟩ := exists_orbit_walk hm seed hseed e v
  obtain ⟨a, hw, hi, ha⟩ := install hr hE e v
  exact ⟨z, a, ho, ht, hw, hi, ha⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis
