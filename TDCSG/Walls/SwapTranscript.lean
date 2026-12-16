/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SwapTranscriptBasic
public import TDCSG.Walls.PricedEdgeBasic
import TDCSG.DiskUnion
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Set.Finite.List

/-!
# Finite transcripts separate bounded arrivals from zero
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Scan.SwapTranscript

variable {n : ℕ} {r : ℝ} {x y z : ℂ} {u v w : List Letter}

/-- Chronological concatenation of k copies of a word. -/
def repeatWord (w : List Letter) : ℕ → List Letter
  | 0 => []
  | k + 1 => w ++ repeatWord w k

@[simp] theorem length_repeatWord (w : List Letter) (k : ℕ) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih, Nat.add_mul, Nat.add_comm]

private theorem repeatWord_succ_right (w : List Letter) (k : ℕ) :
    repeatWord w (k + 1) = repeatWord w k ++ w := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp only [repeatWord, List.append_assoc, ← ih]

private theorem crossing_self (hz : applyWord n r w 0 = z) :
    applyWord n r (crossing w) z = -z := by
  linear_combination crossing_translation hz (y := z) rfl

private theorem crossing_repeat (hz : applyWord n r w 0 = z) (k : ℕ)
    (h : bits n r (repeatWord (crossing w) k) z = bits n r (repeatWord (crossing w) k) (-z)) :
    applyWord n r (repeatWord (crossing w) k) z = (1 - 2 * (k : ℂ)) * z ∧
    bits n r (crossing w) (applyWord n r (repeatWord (crossing w) k) z) =
      bits n r (crossing w) z := by
  induction k with
  | zero => simp [repeatWord, applyWord]
  | succ k ih =>
    rw [repeatWord_succ_right] at h
    obtain ⟨hp, hlast⟩ := bits_append_eq h
    obtain ⟨he, hb⟩ := ih hp
    have hs : applyWord n r (repeatWord (crossing w) (k + 1)) z =
        applyWord n r (repeatWord (crossing w) k) (-z) := by
      rw [repeatWord, applyWord_append, crossing_self hz]
    refine ⟨?_, (congrArg (bits n r (crossing w)) hs).trans (hlast.symm.trans hb)⟩
    rw [repeatWord_succ_right, applyWord_append, crossing_translation hz hb.symm, he,
      Nat.cast_succ]
    ring

private theorem norm_le (hr : 1 ≤ r) (hx : x ∈ orbit n n r r 0) : ‖x‖ ≤ r + 1 := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hzero : (0 : ℂ) ∈ diskUnion r r := .inl (by
    simpa [leftDisk, mem_closedBall, dist_eq_norm, leftCenter] using hr)
  simpa [add_comm, max_self] using norm_le_of_mem_diskUnion (apply_mem_diskUnion hg hzero)

private theorem landing_ne (hu : applyWord n r u 0 = x) (hv : applyWord n r v 0 = y)
    (hne : x ≠ y) : applyWord n r (v ++ undo u) 0 ≠ 0 := by
  intro he
  rw [applyWord_append, hv] at he
  have hx := apply_undo n r u 0
  rw [hu] at hx
  have hij := congrArg (applyWord n r (undo (undo u))) (hx.trans he.symm)
  exact hne (by simpa only [apply_undo] using hij)

/-- For two specified arrivals, one of two specified experiments separates them.
The common prefix undoes the first arrival route. Each remaining word repeats
the crossing of the adjusted second route, with or without swapping centers. -/
theorem two_probes (hr : 1 ≤ r)
    (hu : applyWord n r u 0 = x) (hv : applyWord n r v 0 = y) (k : ℕ)
    (hk : r + 1 < (2 * (k : ℝ) - 1) * ‖applyWord n r (v ++ undo u) 0‖) :
    let q := repeatWord (crossing (v ++ undo u)) k
    bits n r (undo u ++ q) x ≠ bits n r (undo u ++ q) y ∨
      bits n r (undo u ++ swap q) x ≠ bits n r (undo u ++ swap q) y := by
  dsimp only
  by_contra! h
  let z := applyWord n r (v ++ undo u) 0
  let q := repeatWord (crossing (v ++ undo u)) k
  have h₀ : applyWord n r (undo u) x = 0 := hu ▸ apply_undo n r u 0
  have hz : applyWord n r (undo u) y = z := by rw [← hv, ← applyWord_append]
  have h₁ : bits n r q 0 = bits n r q z := by
    simpa only [h₀, hz] using (bits_append_eq h.1).2
  have h₂ : bits n r (swap q) 0 = bits n r (swap q) z := by
    simpa only [h₀, hz] using (bits_append_eq h.2).2
  have hs₀ := bits_swap_neg (n := n) (r := r) q 0
  rw [neg_zero] at hs₀
  have hs := bits_swap_neg (n := n) (r := r) q (-z)
  rw [neg_neg] at hs
  have hc : bits n r q z = bits n r q (-z) := h₁.symm.trans (hs₀.symm.trans (h₂.trans hs))
  have hm := (crossing_repeat (n := n) (r := r) (w := v ++ undo u) rfl k hc).1
  have hmem : applyWord n r q z ∈ orbit n n r r 0 :=
    applyWord_mem_orbit _ (applyWord_mem_orbit _ (mem_orbit_self ..))
  have hbound := norm_le hr hmem
  have hcoeff : (1 - 2 * (k : ℂ)) = ((1 - 2 * (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hm, hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hle := mul_le_mul_of_nonneg_right (neg_le_abs (1 - 2 * (k : ℝ))) (norm_nonneg z)
  exact hk.not_ge (by linarith)

/-- All distinct sites on the closed zero orbit have different finite records. -/
theorem exists_distinguishing_word (hr : 1 ≤ r) (hx : x ∈ orbit n n r r 0)
    (hy : y ∈ orbit n n r r 0) (hne : x ≠ y) :
    ∃ w : List Letter, bits n r w x ≠ bits n r w y := by
  obtain ⟨g, hg, hx⟩ := hx
  obtain ⟨f, hf, hy⟩ := hy
  obtain ⟨u, hu⟩ := exists_applyWord_eq hg
  obtain ⟨v, hv⟩ := exists_applyWord_eq hf
  have hxu := (hu 0).trans hx
  have hyv := (hv 0).trans hy
  let z := applyWord n r (v ++ undo u) 0
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (landing_ne hxu hyv hne)
  obtain ⟨k, hk⟩ := exists_nat_gt ((r + 1) / ‖z‖ + 1)
  have hp := (div_lt_iff₀ hz).mp (show (r + 1) / ‖z‖ < (k : ℝ) - 1 by linarith)
  have hq : r + 1 < (2 * (k : ℝ) - 1) * ‖z‖ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]
  rcases two_probes hr hxu hyv k hq with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- At every equal order, all arrivals from zero within a fixed length bound
are separated by the complete record at some common finite depth. -/
theorem exists_uniform_depth (n : ℕ) {r : ℝ} (hr : 1 ≤ r) (L : ℕ) :
    ∃ D : ℕ, ∀ (u v : List Letter), u.length ≤ L → v.length ≤ L →
      Same n r D (applyWord n r u 0) (applyWord n r v 0) →
        applyWord n r u 0 = applyWord n r v 0 := by
  classical
  let W := {w : List Letter // w.length ≤ L}
  let : Finite Letter := Finite.of_surjective (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i)
    (by
      intro l
      cases l
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  let : Finite W := (List.finite_length_le Letter L).to_subtype
  have hp (p : W × W) : ∃ w : List Letter,
      applyWord n r p.1.val 0 ≠ applyWord n r p.2.val 0 →
        bits n r w (applyWord n r p.1.val 0) ≠ bits n r w (applyWord n r p.2.val 0) := by
    by_cases hn : applyWord n r p.1.val 0 = applyWord n r p.2.val 0
    · exact ⟨[], fun h ↦ (h hn).elim⟩
    obtain ⟨w, hw⟩ := exists_distinguishing_word hr
      (applyWord_mem_orbit _ (mem_orbit_self ..)) (applyWord_mem_orbit _ (mem_orbit_self ..)) hn
    exact ⟨w, fun _ ↦ hw⟩
  choose w hw using hp
  obtain ⟨D, hD⟩ := (Set.finite_range (fun p ↦ (w p).length)).bddAbove
  refine ⟨D, fun u v hu hv h ↦ ?_⟩
  let p : W × W := (⟨u, hu⟩, ⟨v, hv⟩)
  by_contra hn
  exact hw p hn (h (w p) (hD ⟨p, rfl⟩))

open Five Five.Label Five.PricedEdge

/-- Two supplied routes of length at most L give a distinguishing word of
length at most 28L² + 5L in the fivefold system at radius five halves. -/
theorem distinguishing_word_five_halves {L : ℕ}
    (hx : x ∈ depthImage (5 / 2) L) (hy : y ∈ depthImage (5 / 2) L) (hne : x ≠ y) :
    ∃ q : List Letter, q.length ≤ 28 * L ^ 2 + 5 * L ∧
      bits 5 (5 / 2) q x ≠ bits 5 (5 / 2) q y := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  let z := applyWord 5 (5 / 2) (v ++ undo u) 0
  have hlength : (v ++ undo u).length ≤ 2 * L := by
    simp only [List.length_append, length_undo]
    omega
  have hz : z ∈ depthImage (5 / 2) (2 * L) := ⟨v ++ undo u, hlength, rfl⟩
  have hne₀ : z ≠ 0 := landing_ne hxu hyv hne
  have hsep := endpoint_separation hz (show 0 ∈ depthImage (5 / 2) 0 from ⟨[], le_rfl, rfl⟩) hne₀
  have hlong : longChord ≤ 2 := by
    nlinarith [longChord_sq, Real.goldenRatio_lt_two, longChord_pos]
  have hs : 1 ≤ 4 * (L : ℝ) * ‖z‖ := by
    refine hsep.trans ?_
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero, dist_zero_right]
    calc
      longChord * (2 * (L : ℝ)) * ‖z‖ ≤ 2 * (2 * (L : ℝ)) * ‖z‖ := by gcongr
      _ = _ := by ring
  have hk : 5 / 2 + 1 < (2 * ((7 * L + 1 : ℕ) : ℝ) - 1) * ‖z‖ := by
    push_cast
    nlinarith [norm_pos_iff.mpr hne₀]
  let q := repeatWord (crossing (v ++ undo u)) (7 * L + 1)
  have hq : (undo u ++ q).length ≤ 28 * L ^ 2 + 5 * L := by
    change (undo u ++ repeatWord (crossing (v ++ undo u)) (7 * L + 1)).length ≤ _
    rw [List.length_append, length_undo, length_repeatWord, length_crossing]
    calc
      u.length + (7 * L + 1) * (2 * (v ++ undo u).length) ≤ L + (7 * L + 1) * (2 * (2 * L)) :=
        Nat.add_le_add hu (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlength))
      _ = _ := by ring
  rcases two_probes (by norm_num : (1 : ℝ) ≤ 5 / 2) hxu hyv _ hk with h | h
  · exact ⟨_, hq, h⟩
  · exact ⟨_, by simpa only [List.length_append, length_swap] using hq, h⟩

/-- At radius five halves the complete disk record to quadratic depth is
injective on the fivefold zero arrivals of bounded depth. -/
theorem same_five_halves_iff {L : ℕ} (hx : x ∈ depthImage (5 / 2) L)
    (hy : y ∈ depthImage (5 / 2) L) : Same 5 (5 / 2) (28 * L ^ 2 + 5 * L) x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun e w _ ↦ e ▸ rfl⟩
  by_contra hne
  obtain ⟨q, hq, hbits⟩ := distinguishing_word_five_halves hx hy hne
  exact hbits (h q hq)

/-- A distinct zero-orbit competitor with the same quadratic-depth record exceeds
the reference arrival budget. -/
theorem cost_gt_of_same_five_halves {L : ℕ} (hx : x ∈ depthImage (5 / 2) L)
    (hy : y ∈ orbit 5 5 (5 / 2) (5 / 2) 0) (hne : x ≠ y)
    (h : Same 5 (5 / 2) (28 * L ^ 2 + 5 * L) x y) : L < zeroCost hy := by
  by_contra! hc
  obtain ⟨v, hv, he⟩ := mem_depthImage_zeroCost hy
  exact hne ((same_five_halves_iff hx ⟨v, hv.trans hc, he⟩).1 h)

private theorem returning_length_le {F : List (List Letter)} {D : ℕ}
    (hF : ∀ w ∈ F, w.length ≤ D) : (schedule F).length ≤ F.length * (2 * D) := by
  induction F with
  | nil => simp [schedule]
  | cons w F ih =>
    have hw := hF w (List.mem_cons_self ..)
    have ht := ih fun v hv ↦ hF v (List.mem_cons_of_mem _ hv)
    simp only [schedule, List.flatMap_cons, List.length_append, length_undo, List.length_cons,
      Nat.add_mul, one_mul] at *
    omega

/-- A fixed list of m fivefold candidates of arrival depth at most L has one
returning experiment of length at most 2m²(28L² + 5L), independent of the input site. -/
theorem exists_returning_word_five_halves {L : ℕ} (S : List ℂ)
    (hS : ∀ x ∈ S, x ∈ depthImage (5 / 2) L) :
    ∃ w : List Letter, w.length ≤ S.length ^ 2 * (2 * (28 * L ^ 2 + 5 * L)) ∧
      (∀ x, applyWord 5 (5 / 2) w x = x) ∧
      ∀ x ∈ S, ∀ y ∈ S, bits 5 (5 / 2) w x = bits 5 (5 / 2) w y → x = y := by
  classical
  let α := {x // x ∈ S}
  have hp (p : α × α) : ∃ q : List Letter, q.length ≤ 28 * L ^ 2 + 5 * L ∧
      (p.1.val ≠ p.2.val → bits 5 (5 / 2) q p.1.val ≠ bits 5 (5 / 2) q p.2.val) := by
    by_cases hn : p.1.val ≠ p.2.val
    · obtain ⟨q, hq, hd⟩ := distinguishing_word_five_halves
        (hS _ p.1.property) (hS _ p.2.property) hn
      exact ⟨q, hq, fun _ ↦ hd⟩
    exact ⟨[], Nat.zero_le _, fun h ↦ (hn h).elim⟩
  choose q hq using hp
  let P := S.attach ×ˢ S.attach
  let F := P.map q
  have hF : ∀ w ∈ F, w.length ≤ 28 * L ^ 2 + 5 * L := by
    intro w hw
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
    exact (hq p).1
  have hlen : F.length = S.length ^ 2 := by
    simp only [F, P, List.length_map, List.length_product, List.length_attach, pow_two]
  refine ⟨schedule F, hlen ▸ returning_length_le hF, apply_schedule 5 (5 / 2) F, ?_⟩
  intro x hx y hy he
  by_contra hn
  let p : α × α := (⟨x, hx⟩, ⟨y, hy⟩)
  have hp' : p ∈ P := List.mem_product.mpr ⟨List.mem_attach .., List.mem_attach ..⟩
  exact (hq p).2 hn (bits_of_schedule he (List.mem_map.mpr ⟨p, hp', rfl⟩))

end TDCSG.Scan.SwapTranscript

end
