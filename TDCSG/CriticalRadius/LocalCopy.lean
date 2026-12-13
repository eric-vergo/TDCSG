/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk

/-!
# Smaller copies of two-disk orbits

Two folded walks with distinct rotational parts and close endpoints give a rotation about a
nearby center. Negation gives a second center and hence a scaled copy of a two-disk orbit.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius.LocalCopy

open FoldedWalk (physical symmetrizedOrbit zeta)

/-- Offsetting a folded start changes the sign of the offset at each step. -/
theorem word_add (n : ℕ) (w : List ℕ) (z x : ℂ) :
    FoldedWalk.word n w (z + x) = FoldedWalk.word n w z + (-1 : ℂ) ^ w.length * x := by
  induction w generalizing z x with
  | nil => simp
  | cons k w ih =>
    rw [FoldedWalk.word_cons, FoldedWalk.word_cons,
      show FoldedWalk.step n k (z + x) = FoldedWalk.step n k z + -x by
        simp only [FoldedWalk.step_apply]; ring,
      ih, List.length_cons, pow_succ]
    ring

/-- A uniform offset costs at most its norm in the folded radius. -/
theorem wordValid_add {n : ℕ} {w : List ℕ} {s ε : ℝ} {z x : ℂ}
    (hw : FoldedWalk.WordValid n s w z) (hx : ‖x‖ ≤ ε) :
    FoldedWalk.WordValid n (s + ε) w (z + x) := by
  induction w generalizing z x with
  | nil => exact (norm_add_le z x).trans (add_le_add hw.norm_le hx)
  | cons k w ih =>
    refine ⟨(norm_add_le z x).trans (add_le_add hw.norm_le hx), ?_⟩
    have hstep : FoldedWalk.step n k (z + x) = FoldedWalk.step n k z + -x := by
      simp only [FoldedWalk.step_apply]
      ring
    rw [hstep]
    exact ih hw.2 (by simpa only [norm_neg] using hx)

/-- Every power of the positive rotation factor has norm one. -/
theorem norm_zeta_pow (n k : ℕ) : ‖zeta n ^ k‖ = 1 := by
  simp only [norm_pow, FoldedWalk.zeta, Letter.norm_factor, one_pow]

/-- Within the available radius margin, an even folded word preserves offsets from its
rotated starting point. -/
theorem rotated_word_offset {n j : ℕ} {r s : ℝ} {x : ℂ} {w : List ℕ}
    (hw : Even w.length) (hvalid : FoldedWalk.WordValid n s w (zeta n ^ j / 2))
    (hx : ‖x‖ ≤ r / 2 - s) :
    FoldedWalk.WordValid n (r / 2) w (zeta n ^ j * (1 / 2 + x)) ∧
      FoldedWalk.word n w (zeta n ^ j * (1 / 2 + x)) =
        FoldedWalk.word n w (zeta n ^ j / 2) + zeta n ^ j * x := by
  have hvalid' := wordValid_add hvalid (show ‖zeta n ^ j * x‖ ≤ r / 2 - s by
    rwa [norm_mul, norm_zeta_pow, one_mul])
  rw [add_sub_cancel] at hvalid'
  have harg : zeta n ^ j / 2 + zeta n ^ j * x = zeta n ^ j * (1 / 2 + x) := by ring
  rw [harg] at hvalid'
  exact ⟨hvalid', by rw [← harg, word_add, hw.neg_one_pow, one_mul]⟩

private theorem rotated_word_mem_iff {n j : ℕ} {r s : ℝ} {seed x : ℂ} {w : List ℕ}
    (hn : n ≠ 0) (hw : Even w.length)
    (hvalid : FoldedWalk.WordValid n s w (zeta n ^ j / 2)) (hx : ‖x‖ ≤ r / 2 - s) :
    physical (FoldedWalk.word n w (zeta n ^ j / 2) + zeta n ^ j * x) ∈
      symmetrizedOrbit n r seed ↔ 2 * x ∈ symmetrizedOrbit n r seed := by
  obtain ⟨hvalid', hword⟩ := rotated_word_offset hw hvalid hx
  have hnorm : ‖(1 / 2 : ℂ) + x‖ ≤ r / 2 := by
    simpa only [norm_mul, norm_zeta_pow, one_mul] using hvalid'.norm_le
  have hphys : physical (1 / 2 + x) = 2 * x := by unfold physical; ring
  rw [← hword, FoldedWalk.word_mem_symmetrizedOrbit_iff hn hvalid',
    FoldedWalk.rotate_mem_symmetrizedOrbit_iff hnorm, hphys]

/-- Two even folded words on rotated copies of (1/2) give an infinite orbit if their endpoint
gap is nonzero and small enough for both scaled rotation disks to fit within the available
radius margin. The relative rotation of the words must generate the clockwise turn. -/
theorem infinite_GG_of_close_folded_words {n j k m : ℕ} {R r s : ℝ} {u seed : ℂ}
    {w v : List ℕ} (hn : n ≠ 0) (hw : Even w.length) (hv : Even v.length)
    (hvalidw : FoldedWalk.WordValid n s w (zeta n ^ j / 2))
    (hvalidv : FoldedWalk.WordValid n s v (zeta n ^ k / 2))
    (hrot : zeta n ^ j = zeta n ^ k * u) (hpow : u ^ m = Letter.factor n .a)
    (hparts : zeta n ^ k ≠ zeta n ^ j)
    (hinf : (orbit n n R R seed).Infinite) :
    let d := FoldedWalk.word n w (zeta n ^ j / 2) - FoldedWalk.word n v (zeta n ^ k / 2)
    d ≠ 0 → (1 + R) * (‖d‖ / ‖zeta n ^ k - zeta n ^ j‖) ≤ r / 2 - s →
    Infinite (GG n n r r) := by
  intro d hd hmargin
  let c := d / (zeta n ^ k - zeta n ^ j)
  let S := symmetrizedOrbit n r (2 * (c * seed))
  have hc : c ≠ 0 := div_ne_zero hd (sub_ne_zero.mpr hparts)
  have hu : ‖u‖ = 1 := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖) hrot
    simpa only [norm_mul, norm_zeta_pow, one_mul] using h.symm
  have hcenter : (zeta n ^ k - zeta n ^ j) * c = d := by
    dsimp only [c]
    field_simp [sub_ne_zero.mpr hparts]
  have hfit {x : ℂ} (hx : ‖x - c‖ ≤ R * ‖c‖) : ‖x‖ ≤ r / 2 - s :=
    calc
      ‖x‖ = ‖x - c + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ R * ‖c‖ + ‖c‖ := add_le_add_left hx _
      _ = (1 + R) * ‖c‖ := by ring
      _ ≤ r / 2 - s := by simpa only [c, norm_div] using hmargin
  have hstep {x : ℂ} (hx : ‖x - c‖ ≤ R * ‖c‖) (hxS : 2 * x ∈ S) :
      2 * (c + u * (x - c)) ∈ S := by
    let y := c + u * (x - c)
    have hy : ‖y - c‖ ≤ R * ‖c‖ := by
      simpa only [y, add_sub_cancel_left, norm_mul, hu, one_mul] using hx
    have hjoined : FoldedWalk.word n w (zeta n ^ j / 2) + zeta n ^ j * x =
        FoldedWalk.word n v (zeta n ^ k / 2) + zeta n ^ k * y := calc
      _ = FoldedWalk.word n v (zeta n ^ k / 2) + d + (zeta n ^ k * u) * x := by
        rw [← hrot]
        dsimp only [d]
        ring
      _ = _ := by rw [← hcenter, hrot]; dsimp only [y]; ring
    have hm := (rotated_word_mem_iff hn hw hvalidw (hfit hx)).2 hxS
    rw [hjoined] at hm
    exact (rotated_word_mem_iff hn hv hvalidv (hfit hy)).1 hm
  have hturn {x : ℂ} (hx : ‖x - c‖ ≤ R * ‖c‖) (hxS : 2 * x ∈ S) :
      2 * (c + Letter.factor n .a * (x - c)) ∈ S := by
    have hiter (l : ℕ) : 2 * (c + u ^ l * (x - c)) ∈ S := by
      induction l with
      | zero => simpa only [pow_zero, one_mul, add_sub_cancel] using hxS
      | succ l ih =>
        have hb : ‖c + u ^ l * (x - c) - c‖ ≤ R * ‖c‖ := by
          simpa only [add_sub_cancel_left, norm_mul, norm_pow, hu, one_pow, one_mul] using hx
        convert hstep hb ih using 2
        rw [pow_succ']
        ring
    simpa only [hpow] using hiter m
  let f : ℂ → ℂ := fun x ↦ 2 * (c * x)
  let T := f ⁻¹' S
  have hgenA : MapsTo (permA n R) T T := by
    intro z hz
    change f z ∈ S at hz
    change f (permA n R z) ∈ S
    by_cases h : z ∈ leftDisk R
    · have hnorm : ‖z - (-1)‖ ≤ R := by
        simpa only [leftDisk, mem_closedBall, leftCenter, dist_eq_norm] using h
      have hb : ‖-(c * z) - c‖ ≤ R * ‖c‖ := calc
        _ = ‖z - (-1)‖ * ‖c‖ := by
          rw [← norm_mul, show -(c * z) - c = -((z - (-1)) * c) by ring, norm_neg]
        _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      rw [permA_apply, genA, diskRotation_of_mem h]
      have he : f (rotation n leftCenter z) =
          2 * (-(c + Letter.factor n .a * (- (c * z) - c))) := by
        change 2 * (c * (-1 + Letter.factor n .a * (z - (-1)))) = _
        ring
      rw [he, mul_neg]
      exact FoldedWalk.neg_mem_symmetrizedOrbit hn
        (hturn hb
          (by rw [mul_neg]; exact FoldedWalk.neg_mem_symmetrizedOrbit hn hz))
    · rwa [permA_apply, genA, diskRotation_of_notMem h]
  have hneg {z : ℂ} (hz : z ∈ T) : -z ∈ T := by
    change f (-z) ∈ S
    have hf : f (-z) = -f z := by simp only [f, mul_neg]
    rw [hf]
    exact FoldedWalk.neg_mem_symmetrizedOrbit hn hz
  have hgenB : MapsTo (permB n R) T T := by
    intro z hz
    have he : -(permA n R (-z)) = permB n R z := by
      simpa only [permA, permB, leftCenter, rightCenter, neg_neg] using
        FoldedWalk.neg_diskPerm n R leftCenter (-z)
    rw [← he]
    exact hneg (hgenA (hneg hz))
  have hsub : orbit n n R R seed ⊆ T := by
    apply orbit_subset
    · exact mem_iUnion₂.2 ⟨f seed, by simp [f], mem_orbit_self n n r r _⟩
    · exact mem_preserving_of_mapsTo hn (iterate_genA_self hn R) hgenA
    · exact mem_preserving_of_mapsTo hn (iterate_genB_self hn R) hgenB
  apply infinite_GG_of_infinite_orbit (p := f seed)
  intro hfin
  have hf : Function.Injective f :=
    (mul_right_injective₀ (show (2 : ℂ) ≠ 0 by norm_num)).comp (mul_right_injective₀ hc)
  exact hinf (((FoldedWalk.finite_symmetrizedOrbit hn hfin).preimage hf.injOn).subset hsub)

end TDCSG.CriticalRadius.LocalCopy
