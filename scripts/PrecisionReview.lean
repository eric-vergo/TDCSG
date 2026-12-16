/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent probes of the precision results -/

open TDCSG.Tiling TDCSG.Tiling.Distance

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.PrecisionReview

open StripLabels PatternCapacity SeparatedMasks

private def swaps : Word 3 := ![true, false, true]

private def boundary : Fin 4 → ℕ := ![0, 2, 3, 4]

private theorem concrete_menu (r : Fin 12)
    (h : ∀ i, PatternSynthesis.row (m := 6) r (partner swaps i) =
      PatternSynthesis.row r i) :
    ∃ (j : Fin 4) (o : Bool), PatternSynthesis.row r = cut 6 (boundary j) o := by
  have he : ∀ r : Fin 12,
      (∀ i, PatternSynthesis.row (m := 6) r (partner swaps i) =
        PatternSynthesis.row r i) →
      ∃ (j : Fin 4) (o : Bool), ∀ i, PatternSynthesis.row r i = cut 6 (boundary j) o i := by
    decide +kernel
  obtain ⟨j, o, hjo⟩ := he r h
  exact ⟨j, o, funext hjo⟩

private def anchor (first : Fin 4) : Word 6 :=
  fun i ↦ (![20, 21, 17, 25] first : ℕ).testBit i.val

private def alternate (first missed : Fin 4) : Word 6 :=
  fun i ↦ ((![![5, 17, 24, 12], ![4, 16, 25, 13],
    ![0, 20, 29, 9], ![8, 28, 21, 1]] first missed) : ℕ).testBit i.val

private theorem collision_table (first missed j : Fin 4) (o : Bool) (h : missed ≠ first) :
    (mismatches (anchor first) (cut 6 (boundary j) o) =
      mismatches (alternate first missed) (cut 6 (boundary j) o)) ↔ j ≠ missed := by
  revert first missed j o h
  decide +kernel

private theorem available_concrete (j : Fin 4) : Realizable (relabel swaps)
    (cut 6 (boundary j) false) := by
  let n : Fin 7 := ⟨boundary j, by revert j; decide +kernel⟩
  have he : cut 6 (boundary j) false = prefixWord n := by
    funext i
    simp [cut, prefixWord, n]
  rw [he]
  apply prefix_realized (by decide)
  change ∀ i : Fin 3, swaps i = true → boundary j ≠ 2 * i.val + 1
  revert j
  decide +kernel

/-- An explicitly tabulated collision defeats every three-read policy on this placement. -/
theorem three_reads_fail : ¬ AdaptiveProfile.Extracts (relabel swaps) 3 := by
  classical
  intro h
  obtain ⟨next, hnext⟩ := h
  have hm (p : Admissible (relabel swaps)) :
      ∃ (j : Fin 4) (o : Bool), ∀ u : Word 6,
        profile (relabel swaps) u p = 4 ^ mismatches u (cut 6 (boundary j) o) := by
    obtain ⟨w, b, hp⟩ := p.property
    have hr : Realizable (relabel swaps) w := ⟨_, _, _, hp⟩
    obtain ⟨hs, he⟩ := (relabel_menu (by decide) swaps w).mp hr
    obtain ⟨r, _, rfl⟩ := (strip_menu (by decide) w).mp hs
    obtain ⟨j, o, hj⟩ := concrete_menu r he
    refine ⟨j, o, fun u ↦ ?_⟩
    rw [profile, physical, hp, hj, (ranks _ _).2]
  choose key orient hkey using hm
  let first := key (next [])
  let u := anchor first
  let ask (i : Fin 3) := key (next (AdaptiveProfile.transcript next u i.val))
  have hc : (Finset.univ.image ask).card < (Finset.univ : Finset (Fin 4)).card :=
    Finset.card_image_le.trans_lt (by decide)
  obtain ⟨missed, _, hmissed⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hmiss (i : Fin 3) : ask i ≠ missed :=
    fun he ↦ hmissed (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  have hn : missed ≠ first := (hmiss 0).symm
  let v := alternate first missed
  have ht : AdaptiveProfile.transcript next u 3 = AdaptiveProfile.transcript next v 3 := by
    apply AdaptiveProfile.transcript_eq_of_agree
    intro i hi
    let p := next (AdaptiveProfile.transcript next u i)
    change profile (relabel swaps) u p = profile (relabel swaps) v p
    rw [hkey, hkey, (collision_table first missed (key p) (orient p) hn).mpr (hmiss ⟨i, hi⟩)]
  have hd := profile_iff.mp (hnext u v ht) _ (available_concrete missed)
  exact ((collision_table first missed missed false hn).mp hd) rfl

/-- One more read identifies the profile on the same two-exchange placement. -/
theorem four_reads_suffice : AdaptiveProfile.Extracts (relabel swaps) 4 := by
  apply (AdaptiveProfile.relabel_extracts_iff (by decide) _ _).mpr
  decide +kernel

/-- Exchanging the first two hidden bits can preserve every rank while changing the word. -/
theorem hidden_words_can_collide :
    ∃ u v : Word 6, u ≠ v ∧ profile (relabel swaps) u = profile (relabel swaps) v := by
  let u : Word 6 := fun i ↦ decide (i = 0)
  let v : Word 6 := fun i ↦ decide (i = 1)
  refine ⟨u, v, ?_, (record_iff (by decide)).mpr ?_⟩
  · intro h
    exact (by decide : true ≠ false) (congrFun h 0)
  · have h : ∀ i, record swaps u i = record swaps v i := by decide +kernel
    exact funext h

open Real Clearance

private noncomputable def repeatedDiameters (a : Fin 2 × Site) : ℂ :=
  if a.2.1 then (if a.2.2 then Complex.I else -Complex.I)
  else if a.2.2 then 1 else -1

private theorem diameter_witness (b : Bool) :
    Witness repeatedDiameters (if b then -(π / 4) else π / 4)
      0 (fun _ ↦ b) (fun _ ↦ true) (sin (π / 4)) := by
  rintro ⟨i, a, d⟩
  cases b <;> cases a <;> cases d <;>
    norm_num [mem_oriented, repeatedDiameters, proj, cos_neg, sin_neg,
      cos_pi_div_four, sin_pi_div_four]

/-- Repeated endpoints attain equality in the two-word packing bound at width two. -/
theorem packing_equality_with_repeats :
    ∃ z : Fin 2 × Site → ℂ, (∀ a, z a ∈ Metric.closedBall 0 1) ∧
      ¬ Function.Injective z ∧
      ∃ w : Fin 2 → Word 2, Function.Injective w ∧
        ∀ i, ∃ θ h b, Witness z θ h (w i) b (sin (π / (2 * (2 : ℕ)))) := by
  refine ⟨repeatedDiameters, ?_, ?_, fun i _ ↦ decide (i = 1), ?_, ?_⟩
  · rintro ⟨i, a, d⟩
    cases a <;> cases d <;> simp [repeatedDiameters, Metric.mem_closedBall, dist_eq_norm]
  · intro hi
    have h := hi (show repeatedDiameters (0, false, true) =
      repeatedDiameters (1, false, true) from rfl)
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  · intro i j h
    have he : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
    exact he i j (congrFun h 0)
  · intro i
    let b := decide (i = 1)
    refine ⟨if b then -(π / 4) else π / 4, 0, fun _ ↦ true, ?_⟩
    have h : (π / (2 * (2 : ℕ)) : ℝ) = π / 4 := by norm_num
    rw [h]
    exact diameter_witness b

/-- An open disk supports an injective minimum-width encoder below the supremum. -/
theorem open_disk_positive : FitsWith (Metric.ball 0 2) 4 2 (sin (π / 8)) := by
  have hs : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  refine of_dense (c := 0) (R := 2) (k := 2) ?_ (by norm_num) hs (by decide) ?_
  · rw [closure_ball (0 : ℂ) (show (2 : ℝ) ≠ 0 by norm_num)]
  · rw [show 4 * (↑(2 : ℕ) : ℝ) = 8 by norm_num]
    linarith

/-- At the supremum even an arbitrarily wide register in the closed disk fails. -/
theorem closed_disk_endpoint_fails :
    ¬ ∃ m, FitsWith (Metric.closedBall 0 2) m 2 (2 * sin (π / 8)) := by
  rintro ⟨m, hm⟩
  have hs : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h := hm.lt Set.Subset.rfl (by norm_num) (by positivity) (by decide)
  norm_num at h

#print axioms three_reads_fail
#print axioms four_reads_suffice
#print axioms hidden_words_can_collide
#print axioms packing_equality_with_repeats
#print axioms open_disk_positive
#print axioms closed_disk_endpoint_fails

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.PrecisionReview

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.PrecisionReview

open Polynomial PhaseStability

private def eight : Finset ℕ := {1, 10, 19, 28, 2, 11, 4, 5}

private theorem eight_bound {p : ℂ[X]} (hp : Valid 8 p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ t ∈ eight, ‖sample 512 p t‖ ≤ δ) (i : ℕ) :
    ‖p.coeff i‖ ≤ 54000000000 * Real.log 512 * δ := by
  apply bound_of_odd (by decide) hp hδ hs
  apply row_pair_bound hp hδ (s := 1) (u := 2) (v := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    _ (hs 2 (by decide)) (hs 11 (by decide))
  intro k
  exact hs _ ((by decide : ∀ j : Fin 4, 1 + 9 * j.val ∈ eight) k)

/-- Eight readings suffice for injectivity on a mask with a complete row and an external pair. -/
theorem eight_complex_injective :
    eight ⊆ times ∧ eight.card = 8 ∧
      ∀ p q : ℂ[X], Valid 8 p → Valid 8 q →
        (∀ t ∈ eight, sample 512 p t = sample 512 q t) → p = q := by
  refine ⟨by decide, by decide, fun p q hp hq he ↦ ?_⟩
  have hv : Valid 8 (p - q) :=
    ⟨by simp [hp.1, hq.1], (natDegree_sub_le _ _).trans (max_le hp.2 hq.2)⟩
  ext i
  have h := eight_bound hv (le_rfl (a := (0 : ℝ))) (fun t ht ↦ by
    simp [sample_sub, he t ht]) i
  simpa [sub_eq_zero] using h

private def eleven : Finset ℕ := {1, 10, 19, 28, 4, 13, 22, 31, 8, 17, 35}

/-- An eleven-reading mixed mask admits an exact decoder with arbitrarily large local error. -/
theorem eleven_no_local_bound :
    eleven.card = 11 ∧
    ∃ D, Decodes eleven D ∧ ∀ (p : Input) (η M : ℝ), 0 < η →
      ∃ q : Input,
        dist (Set.rangeFactorization (readings eleven) p)
          (Set.rangeFactorization (readings eleven) q) < η ∧
        M < ‖D (Set.rangeFactorization (readings eleven) p) 8 -
          D (Set.rangeFactorization (readings eleven) q) 8‖ := by
  refine ⟨by decide, ?_⟩
  obtain ⟨D, hd, _⟩ := exact_but_discontinuous (S := eleven) (by decide) (by decide)
    ⟨1, by decide, by decide⟩ ⟨8, by decide, by decide⟩ (by decide)
  refine ⟨D, hd, fun p η M hη ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨q, hq, h8, hnear⟩ := prescribe_eighth (S := eleven) (by decide) p.property
    (p.val.coeff 8 - n) hη
  let r : Input := ⟨q, hq⟩
  refine ⟨r, ?_, ?_⟩
  · rw [Subtype.dist_eq, dist_pi_lt_iff hη]
    intro t
    rw [dist_eq_norm]
    exact hnear t t.property
  · rw [hd, hd]
    change M < ‖(mapped p.val).coeff 8 - (mapped q).coeff 8‖
    simpa [mapped, h8] using hn

#print axioms eight_complex_injective
#print axioms eleven_no_local_bound

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.PrecisionReview
