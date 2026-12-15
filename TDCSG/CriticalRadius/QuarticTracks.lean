/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.QuarticTracksShifts
public import TDCSG.CriticalRadius.SpellingReductionMinimum
public import TDCSG.CriticalRadius.SturmianStrictMixed
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Walls.MixedSpelling

/-!
# The infimum of mechanical return radii at quartic orders

At any radius above the first infinite orbit, the same pair of signed
words works at every starting phase. This holds for each irrational
slope in the rotation field when that field has degree four. A rank
criterion applies at other orders. No endpoint attainment is assumed.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.QuarticTracks

open Set Submodule Supercritical Physics.SpinMask Walls.MixedSpelling
open SpellingReduction (Feasible BoundedSize)

variable {m n : ℕ} {p : ℂ} {r s δ a : ℝ}

private theorem active_mono {w : Word} (hw : Active m n r w p) (hrs : r ≤ s) :
    Active m n s w p := by
  induction w with
  | nil => trivial
  | cons t w ih =>
    obtain ⟨b, k⟩ := t
    exact ⟨ih hw.1, hw.2.trans hrs⟩

/-- One pair of global translations, both legal throughout a ball.
The number of generators in the excursion bound is at most the degree. -/
theorem words_of_triple (hN : m.lcm n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (h : HasTriple a (span ℚ (shifts m n r p δ)))
    (hs : r + ((m.lcm n).totient + 2 : ℝ) * δ ≤ s) :
    ∃ (d : ℂ) (w : Bool → Word), d ≠ 0 ∧ ‖d‖ < δ ∧
      (∀ b y, point m n (w b) y = y + (if b then a - 1 else a) • d) ∧
      ∀ z, dist z p ≤ δ → ∀ b, Active m n s (w b) z := by
  classical
  obtain ⟨S, hS, he, hlin⟩ := exists_linearIndependent ℚ (shifts m n r p δ)
  have hcard : S.ncard = Module.finrank ℚ (span ℚ (shifts m n r p δ)) := by
    rw [← finrank_span_set_eq_ncard (show LinearIndepOn ℚ id S from hlin), he]
  have hk : Module.finrank ℚ (cyclotomicField (m.lcm n)).toSubmodule = (m.lcm n).totient :=
    finrank_cyclotomicField_of_ne_zero hN
  let : FiniteDimensional ℚ (cyclotomicField (m.lcm n)).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hk]; exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN))
  have hf : S.Finite := by
    have : Finite S := (hlin.codRestrict (cyclotomicField (m.lcm n)).toSubmodule
      (fun x ↦ shifts_le hN (subset_span (hS x.2)))).finite
    exact Set.toFinite _
  let T := hf.toFinset
  have ht : (T : Set ℂ) ⊆ shifts m n r p δ := hf.coe_toFinset ▸ hS
  have htest : HasTriple a (span ℚ (T : Set ℂ)) := by
    rw [show (T : Set ℂ) = S from hf.coe_toFinset, he]
    exact h
  obtain ⟨d, hd, hn, hl, had⟩ := small_pair_of_triple ha htest hδ
  have hc : T.card ≤ (m.lcm n).totient := by
    rw [ncard_eq_toFinset_card _ hf] at hcard
    exact hcard.le.trans ((Submodule.finrank_mono (shifts_le hN)).trans_eq hk)
  have hb : ∑ v ∈ T, ‖v‖ ≤ (m.lcm n).totient * δ := by
    refine (T.sum_le_card_nsmul (fun v ↦ ‖v‖) δ (fun _ hv ↦ (ht hv).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ.le
  have move (b : Bool) : Translates m n (s - δ) p ((if b then a - 1 else a) • d) := by
    refine translate_span hN ht ?_ ?_
    · cases b
      · exact had
      · simpa only [↓reduceIte, sub_smul, one_smul] using (sub_mem had hd)
    · rw [norm_smul, Real.norm_eq_abs]
      have hle : |if b then a - 1 else a| ≤ 1 := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
          constructor <;> linarith [ha'.1, ha'.2]
      linarith [mul_le_of_le_one_left (norm_nonneg d) hle]
  choose w hw hmap using move
  exact ⟨d, w, hn, hl, hmap, fun z hz b ↦ active_mono ((hw b).shift z) (by linarith)⟩

/-- A common base at the original seed works at every larger radius.
All phases use the same words and even the unselected word is active. -/
theorem tracks_of_triple (hN : m.lcm n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1)
    (h : ∀ δ > 0, HasTriple a (span ℚ (shifts m n r p δ))) (hs : r < s) :
    ∃ (d : ℂ) (w : Bool → Word), d ≠ 0 ∧
      (∀ x, MixedTracks m n s w (bit a x) (fun i ↦ p + site d a x i)) ∧
      ∀ x i b, Active m n s (w b) (p + site d a x i) := by
  let D := ((m.lcm n).totient + 2 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  let δ := (s - r) / D
  have hδ := div_pos (sub_pos.mpr hs) hD
  obtain ⟨d, w, hn, hl, he, hw⟩ := words_of_triple hN ha ha' hδ (h δ hδ) (s := s)
    (by change r + D * ((s - r) / D) ≤ s; rw [mul_div_cancel₀ _ hD.ne']; linarith)
  have active (x i b) : Active m n s (w b) (p + site d a x i) := by
    apply hw
    rw [dist_eq_norm, add_sub_cancel_left, site, norm_smul,
      Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans hl.le
  refine ⟨d, w, hn, fun x ↦ ⟨fun i ↦ active _ _ _, fun i ↦ ?_, ?_⟩, active⟩
  · dsimp only
    rw [site_step ha'.1 ha'.2, he, add_assoc]
  · exact infinite_range_of_injective ((add_right_injective p).comp (site_injective hn ha x))

/-- At every infinite seed of any quartic pair, every field slope works
at each larger radius. The base and the two spellings are phase independent. -/
theorem above (hN : 3 ≤ m.lcm n) (hd : (m.lcm n).totient = 4)
    (hp : (orbit m n r r p).Infinite)
    (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1) (hk : (a : ℂ) ∈ cyclotomicField (m.lcm n))
    (hs : r < s) :
    ∃ (d : ℂ) (w : Bool → Word), d ≠ 0 ∧
      (∀ x, MixedTracks m n s w (bit a x) (fun i ↦ p + site d a x i)) ∧
      ∀ x i b, Active m n s (w b) (p + site d a x i) := by
  have hn : m.lcm n ≠ 0 := by omega
  exact tracks_of_triple hn ha ha' (fun _ hδ ↦ (rankTest_quartic hN hd hk
    (fun _ hz ↦ shifts_size hn hz) (fun _ hε ↦ exists_shift hn hp hδ hε)).triple ha.ne_zero) hs

/-- Every feasible mixed record gives an infinite orbit for the
original two orders. No assumption on the slope field is needed. -/
theorem first_le (h : Admissible m n) (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1)
    (hr : Feasible m n a univ r) : firstRadius m n ≤ r := by
  have hN : m.lcm n ≠ 0 := by have := h.lcm; omega
  obtain ⟨w, _, x, z, hz⟩ := hr
  obtain ⟨y, _, _, hi⟩ := hz.rephase_strict hN ha ha'.1 ha'.2
  have hi' : (orbit m n r r (y 0)).Infinite := by
    apply hi.mono
    rintro _ ⟨u, hu, v, hv, hm⟩
    exact orbit_mono m n hu.le hv.le _ hm
  exact (hasInfinite_iff_firstRadius_le h).mp
    (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit hi'))

/-- The unrestricted mixed placement infimum equals the first radius. -/
theorem mixed (h : Admissible m n) (hd : (m.lcm n).totient = 4)
    (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1) (hk : (a : ℂ) ∈ cyclotomicField (m.lcm n)) :
    IsGLB {r : ℝ | Feasible m n a univ r} (firstRadius m n) := by
  refine ⟨fun _ hr ↦ first_le h ha ha' hr, fun b hb ↦
    le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_⟩
  obtain ⟨p, _, hp⟩ := hasInfinite_firstRadius h
  obtain ⟨_, w, _, hw, _⟩ := above (by have := h.lcm; omega) hd hp ha ha' hk hs
  exact hb (show Feasible m n a univ s from ⟨w, mem_univ _, 0, _, hw 0⟩)

/-- Endpoint feasibility is equivalent to uniform control of all
conjugates of prefix offsets on arbitrarily close competitors. -/
theorem endpoint_iff (h : Admissible m n) (hd : (m.lcm n).totient = 4)
    (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1) (hk : (a : ℂ) ∈ cyclotomicField (m.lcm n)) :
    Feasible m n a univ (firstRadius m n) ↔ ∃ H, BoundedSize m n a univ H := by
  obtain ⟨p, _, hp⟩ := hasInfinite_firstRadius h
  have hN : 3 ≤ m.lcm n := by have := h.lcm; omega
  obtain ⟨_, w, _, hw, _⟩ := above hN hd hp ha ha' hk (lt_add_one _)
  have hne : ∃ r, Feasible m n a univ r := ⟨_, w, mem_univ _, 0, _, hw 0⟩
  rw [← SpellingReduction.attained_iff_bounded_size hN ha ha'.1 ha'.2
    (fun _ _ _ _ ↦ mem_univ _) hne]
  have hi := mixed h hd ha ha' hk
  constructor
  · exact fun hf ↦ ⟨_, hf, hi.1⟩
  · rintro ⟨R, hR⟩
    exact (hi.unique hR.isGLB).symm ▸ hR.1

private theorem expand {w : Bool → Word} {z : ℝ → ℕ → ℂ} (hn : n ≠ 0)
    (hw : ∀ x, MixedTracks n n r w (bit a x) (z x)) :
    ∃ v, ∀ x, ∃ y, Tracks n r v (bit a x) y := by
  have hN : n.lcm n ≠ 0 := by simpa
  have pair (b : Bool) := expand_mixed hN (w b)
  simp only [Nat.lcm_self] at pair
  choose v he hv using pair
  refine ⟨v, fun x ↦ ?_⟩
  have valid (i) := (hv _ _ _).mpr ((hw x).1 i)
  refine ⟨z x, valid, fun i ↦ ?_, (hw x).2.2⟩
  rw [(hw x).2.1, IntervalWalk.applyWord_eq_globalWord_of_valid (valid i), he]

/-- An all-phase criterion in terms of shrinking families of shifts at
one seed. The test itself implies nontrivial orbits above the threshold. -/
theorem equal_of_triple (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1)
    (h : ∀ δ > 0, HasTriple a (span ℚ (shifts n n (criticalRadius n) p δ))) :
    IsGLB {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks n r w (bit a x) z} (criticalRadius n) := by
  constructor
  · rintro r ⟨w, hw⟩
    obtain ⟨z, hz⟩ := hw 0
    obtain ⟨y, _, _, hi⟩ := hz.rephase_strict hn ha ha'.1 ha'.2
    exact criticalRadius_le (infinite_GG_of_infinite_orbit
      (hi.mono (strictOrbit_subset_orbit _ _ _)))
  · intro b hb
    apply le_of_forall_gt_imp_ge_of_dense
    intro s hs
    obtain ⟨d, w, _, hw, _⟩ := tracks_of_triple (Nat.lcm_ne_zero hn hn) ha ha' h hs
    exact hb (a := s) (expand (z := fun x i ↦ p + site d a x i) hn hw)

/-- A line over the real part of the rotation field suffices, even
when the short shifts also span other directions. -/
theorem equal_of_line (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1)
    (hk : (a : ℂ) ∈ cyclotomicField n)
    (h : ∀ δ > 0, ∃ v ∈ span ℚ (shifts n n (criticalRadius n) p δ), v ≠ 0 ∧
      ∀ t : ℝ, (t : ℂ) ∈ cyclotomicField n →
        t • v ∈ span ℚ (shifts n n (criticalRadius n) p δ)) :
    IsGLB {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks n r w (bit a x) z} (criticalRadius n) := by
  apply equal_of_triple (p := p) hn ha ha'
  intro δ hδ
  obtain ⟨v, hv, hn, ht⟩ := h δ hδ
  refine ⟨v, hv, hn, ht a hk, ?_⟩
  rw [smul_smul]
  exact ht _ (by rw [Complex.ofReal_mul]; exact mul_mem hk hk)

private theorem quartic_orders (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    Admissible n n ∧ (n.lcm n).totient = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> unfold Admissible <;> decide

/-- At equal quartic orders the same infimum holds for chronological
letter words required to work at every phase. -/
theorem equal (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ))
    (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    IsGLB {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks n r w (bit a x) z} (criticalRadius n) := by
  obtain ⟨h, hd⟩ := quartic_orders hn
  have hN : 3 ≤ n.lcm n := by have := h.lcm; omega
  have hN' : n.lcm n ≠ 0 := by omega
  have hf := hasInfinite_firstRadius h
  rw [firstRadius_eq_criticalRadius] at hf
  obtain ⟨p, _, hp⟩ := hf
  refine equal_of_triple (p := p) (by simpa using hN') ha ha' fun _ hδ ↦
    (rankTest_quartic hN hd (by simpa using hk) (fun _ hz ↦ shifts_size hN' hz)
      (fun _ hε ↦ exists_shift hN' hp hδ hε)).triple ha.ne_zero

/-- A nonempty all-phase set with an algebraic infimum. -/
theorem algebraic (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ))
    (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    let A := {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks n r w (bit a x) z}
    A.Nonempty ∧ sInf A = criticalRadius n ∧ IsAlgebraic ℚ (sInf A) := by
  intro A
  have hi := equal hn ha ha' hk
  have hne : A.Nonempty := by
    by_contra h
    have hb : criticalRadius n + 1 ≤ criticalRadius n :=
      hi.2 (fun r hr ↦ (h ⟨r, hr⟩).elim)
    linarith
  refine ⟨hne, hi.csInf_eq hne, ?_⟩
  rw [show sInf A = criticalRadius n from hi.csInf_eq hne]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact isAlgebraic_criticalRadius_five
  · exact isAlgebraic_criticalRadius_eight
  · exact isAlgebraic_criticalRadius_ten
  · exact isAlgebraic_criticalRadius_twelve

/-- At seven, rational rank at least five among the arbitrarily short
shifts at one critical seed would give the all-phase conclusion. -/
theorem seven_of_rank (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1)
    (hk : (a : ℂ) ∈ cyclotomicField 7)
    (h : ∀ δ > 0, 5 ≤ (shifts 7 7 (criticalRadius 7) p δ).finrank ℚ) :
    IsGLB {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks 7 r w (bit a x) z} (criticalRadius 7) := by
  apply equal_of_triple (p := p) (by decide) ha ha'
  intro δ hδ
  apply RankTest.triple _ ha.ne_zero
  refine rankTest_of_degree (by decide : Nat.lcm 7 7 ≠ 0)
    (shifts_le (by decide)) (by simpa using hk) ?_
  have hr := h δ hδ
  unfold Set.finrank at hr
  rw [show (Nat.lcm 7 7).totient = 6 by decide]
  omega

end TDCSG.CriticalRadius.Sturmian.QuarticTracks
