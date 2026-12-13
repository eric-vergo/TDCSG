/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTileConverse
public import TDCSG.Family.SplitCube
import TDCSG.Family.ShiftWord
import TDCSG.Family.SplitChordOrders

/-!
# Split chords and collinear split cubes

A split chord gives a split cube with a zero side. Conversely, a split cube with
collinear sides gives a split chord, using the longer side and the displacement across
the base. Both constructions retain at least half the original width.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Family

private theorem irrational_iff_nsmul_ne_zsmul {a : ℝ} {v : ℂ} (hv : v ≠ 0) :
    Irrational a ↔ ∀ k : ℕ, 0 < k → ∀ i : ℤ, k • (a • v) ≠ i • v := by
  constructor
  · intro ha k hk i he
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul] at he
    exact (ha.natCast_mul hk.ne').ne_int i (smul_left_injective ℝ hv he)
  · intro h
    by_contra ha
    obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational ha
    apply h q.den q.den_pos q.num
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, Rat.cast_def,
      mul_comm, div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]

private theorem cubeFace_zero_right (p v : ℂ) : cubeFace p v 0 = segment ℝ p (p + v) := by
  refine subset_antisymm ?_ (segment_subset_cubeFace _ _ _)
  rintro _ ⟨a, _, ha, _, rfl⟩
  rw [segment_eq_image']
  exact ⟨a, ha, by simp⟩

private theorem hasSplitCube_of_shorter_shift {n M : ℕ} {r ε a : ℝ} {p v d : ℂ}
    (hv : v ≠ 0) (ha : a ∈ Icc 0 1) (hirr : Irrational a) (hd : d = a • v)
    (hwidth : ε ≤ ‖v‖ + ‖d‖) (hV : HasWordCover n r M (segment ℝ p (p + d)) v)
    (hD : HasWordCover n r M (segment ℝ p (p + v)) d) :
    HasSplitCube n r (max M 1) (ε / 2) := by
  classical
  refine ⟨p, v, 0, d, ?_, ?_, ?_, ?_, ⟨a, 0, ha, by simp, by simp [hd]⟩, ?_⟩
  · have hle : ‖d‖ ≤ ‖v‖ := by
      rw [hd, norm_smul, Real.norm_of_nonneg ha.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ha.2
    rw [norm_zero]
    linarith
  · rw [cubeFace_comm, cubeFace_zero_right]
    exact hV.mono_card (le_max_left _ _)
  · refine ⟨{[]}, by simp, fun x _ ↦ ?_⟩
    exact ⟨[], Finset.mem_singleton_self _, fun z ↦ (add_zero z).symm, trivial⟩
  · rw [cubeFace_zero_right]
    exact hD.mono_card (le_max_left _ _)
  · intro k hk i j
    rw [smul_zero, add_zero, hd]
    exact (irrational_iff_nsmul_ne_zsmul hv).mp hirr k hk i

/-- The longer shift of a split chord serves as one side of a split cube, and the
empty word covers the translation by the zero side. -/
theorem HasSplitChord.hasSplitCube {n M : ℕ} {r ε : ℝ} (h : HasSplitChord n r M ε) :
    HasSplitCube n r (max M 1) (ε / 2) := by
  obtain ⟨p, u, v, hu, ⟨a, ha, hirr, hv⟩, hwidth, hU, hV⟩ := h
  rcases le_total a 1 with hle | hge
  · exact hasSplitCube_of_shorter_shift hu ⟨ha.le, hle⟩ hirr hv hwidth hU hV
  have hv₀ : v ≠ 0 := hv ▸ smul_ne_zero ha.ne' hu
  have hu' : u = a⁻¹ • v := by rw [hv, inv_smul_smul₀ ha.ne']
  rw [add_comm] at hwidth
  exact hasSplitCube_of_shorter_shift hv₀ ⟨(inv_pos.mpr ha).le, inv_le_one_of_one_le₀ hge⟩
    hirr.inv hu' hwidth hV hU

private theorem HasWordCover.reverse_segment {n M : ℕ} {r : ℝ} {p v d : ℂ}
    (h : HasWordCover n r M (segment ℝ p (p + v)) d) :
    HasWordCover n r M (segment ℝ (p + d) (p + d + v)) (-d) := by
  classical
  obtain ⟨W, hW, hcover⟩ := h
  refine ⟨W.image (fun w ↦ w.reverse.map inverseLetter), Finset.card_image_le.trans hW, ?_⟩
  rw [segment_eq_image', add_sub_cancel_left]
  rintro _ ⟨t, ht, rfl⟩
  have ht' : p + t • v ∈ segment ℝ p (p + v) := by
    rw [segment_eq_image', add_sub_cancel_left]
    exact mem_image_of_mem _ ht
  obtain ⟨w, hw, hglob, hval⟩ := hcover _ ht'
  refine ⟨_, Finset.mem_image_of_mem _ hw, fun z ↦ ?_, ?_⟩
  · have hz := globalWord_reverse_inverse n w (z + -d)
    rwa [hglob, add_assoc, neg_add_cancel, add_zero] at hz
  · have hx := wordValid_reverse_inverse hval
    rwa [hglob, add_right_comm p _ d] at hx

private theorem HasWordCover.restrict {n M : ℕ} {r : ℝ} {S T : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (hT : T ⊆ S) : HasWordCover n r M T d := by
  obtain ⟨W, hW, hcover⟩ := h
  exact ⟨W, hW, fun x hx ↦ hcover x (hT hx)⟩

private theorem SplitCube.swap {n M : ℕ} {r : ℝ} {p v w d : ℂ}
    (h : SplitCube n r M p v w d) : SplitCube n r M p w v d := by
  refine ⟨h.face_w, h.face_v, cubeFace_comm p v w ▸ h.face_d, ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hd⟩ := h.exists_smul_add_smul
    exact ⟨b, a, hb, ha, hd.trans (add_comm _ _)⟩
  · intro k hk i j
    rw [add_comm]
    exact h.nat_smul_ne k hk j i

private theorem SplitCube.hasSplitChord_of_longer_side {n M : ℕ} {r ε : ℝ} {p v w d : ℂ}
    (h : SplitCube n r M p v w d) (hcol : determinant v w = 0)
    (hle : ‖w‖ ≤ ‖v‖) (hwidth : ε ≤ ‖v‖ + ‖w‖) :
    HasSplitChord n r M (ε / 2) := by
  obtain ⟨a, b, -, -, hd⟩ := h.exists_smul_add_smul
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, norm_zero] at hle
    have hw := norm_eq_zero.mp (hle.antisymm (norm_nonneg _))
    exact h.displacement_ne_zero (by simp [hd, hv, hw])
  have hdet : determinant v d = 0 := by
    rw [hd, (determinant_smul_add_smul v w a b).2, hcol, mul_zero]
  have hperp : determinant v (Complex.I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (mt Complex.normSq_eq_zero.mp hv)
  let t := determinant d (Complex.I * v) / determinant v (Complex.I * v)
  have ht : d = t • v := by
    simpa only [t, hdet, zero_div, zero_smul, add_zero] using
      (eq_smul_add_smul_of_determinant_ne_zero (z := d) hperp)
  have hirr : Irrational t := by
    apply (irrational_iff_nsmul_ne_zsmul hv).mpr
    intro k hk i
    simpa only [ht, zero_zsmul, add_zero] using h.nat_smul_ne k hk i 0
  have hV : HasWordCover n r M (segment ℝ p (p + d)) v := by
    apply h.face_v.restrict
    rw [cubeFace_comm]
    exact segment_subset_cubeFace _ _ _
  have hD := h.face_d.restrict (segment_subset_cubeFace _ _ _)
  have hlen : ε / 2 ≤ ‖v‖ + ‖d‖ := by linarith [norm_nonneg d]
  rcases lt_or_gt_of_ne hirr.ne_zero with hneg | hpos
  · refine ⟨p + d, v, -d, hv, ⟨-t, neg_pos.mpr hneg, hirr.neg, by rw [neg_smul, ht]⟩,
      by rwa [norm_neg], ?_, hD.reverse_segment⟩
    rwa [add_neg_cancel_right, segment_symm]
  · exact ⟨p, v, d, hv, ⟨t, hpos, hirr, ht⟩, hlen, hV, hD⟩

private theorem SplitCube.hasSplitChord_of_determinant_eq_zero {n M : ℕ} {r ε : ℝ}
    {p v w d : ℂ} (h : SplitCube n r M p v w d) (hdet : determinant v w = 0)
    (hwidth : ε ≤ ‖v‖ + ‖w‖) : HasSplitChord n r M (ε / 2) := by
  rcases le_total ‖w‖ ‖v‖ with hle | hle
  · exact h.hasSplitChord_of_longer_side hdet hle hwidth
  have hdet' : determinant w v = 0 := by
    unfold determinant at *
    linarith
  rw [add_comm] at hwidth
  exact h.swap.hasSplitChord_of_longer_side hdet' hle hwidth

/-- A cube with collinear sides yields a split chord of at least half its width
with the same bound on the number of words. -/
theorem SplitCube.hasSplitChord_of_collinear {n M : ℕ} {r : ℝ} {p v w d : ℂ}
    (h : SplitCube n r M p v w d) (hcol : v.re * w.im = v.im * w.re) :
    HasSplitChord n r M ((‖v‖ + ‖w‖) / 2) :=
  h.hasSplitChord_of_determinant_eq_zero (by simp [determinant, hcol]) le_rfl

/-- Split cubes either admit noncollinear sides or give split chords with the same
word bound and at least half the required width. -/
theorem HasSplitCube.exists_noncollinear_or_hasSplitChord {n M : ℕ} {r ε : ℝ}
    (h : HasSplitCube n r M ε) :
    (∃ p v w d, ε ≤ ‖v‖ + ‖w‖ ∧ SplitCube n r M p v w d ∧ determinant v w ≠ 0) ∨
      HasSplitChord n r M (ε / 2) := by
  obtain ⟨p, v, w, d, hwidth, hc⟩ := h
  by_cases hdet : determinant v w = 0
  · exact .inr (hc.hasSplitChord_of_determinant_eq_zero hdet hwidth)
  · exact .inl ⟨p, v, w, d, hwidth, hc, hdet⟩

/-- Each quartic order admits a split cube of positive width at the critical radius,
with at most four words on each face. -/
theorem exists_hasSplitCube_criticalRadius_of_mem_quartic_orders {n : ℕ}
    (h : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ ε > 0, HasSplitCube n (criticalRadius n) 4 ε := by
  obtain ⟨ε, hε, hc⟩ := exists_hasSplitChord_forall_gt_of_mem_quartic_orders h
  have hn : (infiniteRadii n).Nonempty :=
    ⟨criticalRadius n + 1, (hc _ (lt_add_one _)).infinite_GG⟩
  exact ⟨ε / 2, half_pos hε, (hasSplitChord_criticalRadius_of_forall_gt hn hε hc).hasSplitCube⟩

end TDCSG.Family

end
