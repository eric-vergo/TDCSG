/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenCropEdit
public import TDCSG.Walls.GoldenCropReflection

/-!
# Uniform edit fractions for fivefold photographs

At ordinary comparison scales there are few vertices per unit area. At very
small scales, the packing estimate limits how many of the many Penrose vertices
can be matched by each original or inserted photograph site.
-/

public section

open Metric Set Filter TDCSG.CriticalRadius

namespace TDCSG.Five.GoldenPair

open Label

variable {X S : Set ℂ} {p t d : ℂ} {B L : ℝ}

local notation "α" => 1 / (20000000 * B ^ 2)
local notation "η" => 1 / (1000000 * B ^ 2)

private theorem tolerance_bounds (hB : 1 ≤ B) :
    0 ≤ η ∧ η ≤ 1 / 1000000 ∧ B * η ≤ 1 / 1000000 := by
  have hpos : 0 < B := by linarith
  have hη : 0 ≤ η := by positivity
  have he : B ^ 2 * η = 1 / 1000000 := by field_simp
  have hB' : B ≤ B ^ 2 := by nlinarith
  have hh := (mul_le_mul_of_nonneg_right hB' hη).trans_eq he
  exact ⟨hη, (le_mul_of_one_le_left hη hB).trans hh, hh⟩

private theorem fraction_bounds (hB : 1 ≤ B) : 0 ≤ α ∧ α ≤ 1 / 4 := by
  have hpos : 0 < B := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem photograph_crop_coarse (hw : Witnesses X p B) (hB : 1 ≤ B) (hL : 22 ≤ L) :
    ((X ∩ closedBall 0 (L + η)).ncard : ℝ) ≤ 125 * B ^ 2 * L ^ 2 := by
  obtain ⟨hη, hη', hBη⟩ := tolerance_bounds hB
  have hBL : 22 ≤ B * L := by nlinarith
  have h := (hw.crop_count hB (by linarith : 0 ≤ L + η) 0).2
  calc
    _ ≤ 5 * (1 + 4 * B * (L + η)) ^ 2 := h
    _ ≤ 5 * (5 * B * L) ^ 2 := by
      gcongr
      linarith
    _ = _ := by ring

private theorem small_similarity (hw : Witnesses X p B) (hB : 1 ≤ B) (hL : 22 ≤ L)
    (ht : RhombTiling S) (hc : CommonWindow S) (hd : d ≠ 0) (hs : B * ‖d‖ < 1 / 20)
    {e f : CropEdits}
    (he : (e.cost : ℝ) ≤ α * ((X ∩ closedBall 0 L).ncard : ℝ))
    (hf : (f.cost : ℝ) ≤ α * ((((fun x ↦ t + d * x) '' S) ∩ closedBall 0 L).ncard : ℝ)) :
    ¬ Matches (e.apply id X) (f.apply id ((fun x ↦ t + d * x) '' S)) L η := by
  intro hm
  obtain ⟨hη, -, hBη⟩ := tolerance_bounds hB
  obtain ⟨hα, hα'⟩ := fraction_bounds hB
  let s := ‖d‖
  let Y := (fun x ↦ t + d * x) '' S
  let U := (X ∩ closedBall 0 (L + η)) ∪ (↑e.inserted : Set ℂ)
  let V := (Y ∩ closedBall 0 L) \ (↑f.deleted : Set ℂ)
  have hs₀ : 0 < s := norm_pos_iff.mpr hd
  have hB₀ : 0 < B := by linarith
  have hs' : s ≤ 1 / 20 := (le_mul_of_one_le_left hs₀.le hB).trans hs.le
  have hSL : s ≤ L := by linarith
  have hX := (hw.crop_count hB (by linarith : 0 ≤ L + η) 0).1
  have hY := (similarity_crop_upper (t := t) hc hd (by linarith : 0 ≤ L) 0).1
  have hU : U.Finite := hX.union e.inserted.finite_toSet
  have hX' : ((X ∩ closedBall 0 L).ncard : ℝ) ≤ ((X ∩ closedBall 0 (L + η)).ncard : ℝ) := by
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ (closedBall_subset_closedBall
      (by linarith))) hX
  have hU' : (U.ncard : ℝ) ≤ 160 * B ^ 2 * L ^ 2 := by
    have hcount := photograph_crop_coarse hw hB hL
    have hins : (e.inserted.card : ℝ) ≤ (125 * B ^ 2 * L ^ 2) / 4 := by
      have hcost := he.trans (mul_le_mul hα' (hX'.trans hcount) (Nat.cast_nonneg _) (by norm_num))
      unfold CropEdits.cost at hcost
      push_cast at hcost
      linarith [(Nat.cast_nonneg e.deleted.card : (0 : ℝ) ≤ e.deleted.card)]
    have hu : (U.ncard : ℝ) ≤ ((X ∩ closedBall 0 (L + η)).ncard : ℝ) + e.inserted.card := by
      have h := ncard_union_le (X ∩ closedBall 0 (L + η)) (↑e.inserted : Set ℂ)
      rw [ncard_coe_finset] at h
      exact_mod_cast h
    nlinarith [sq_nonneg (B * L)]
  have hV : V ⊆ ⋃ x ∈ U, Y ∩ closedBall x η := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (matches_iff.mp hm).2 y
      ⟨Or.inl ⟨y, ⟨hy.1.1, hy.2⟩, rfl⟩, hy.1.2⟩
    refine mem_iUnion₂.mpr ⟨x, ?_, ⟨hy.1.1, mem_closedBall.mpr hyx⟩⟩
    rcases hx with ⟨u, hu, rfl⟩ | hx
    · refine Or.inl ⟨hu.1, mem_closedBall.mpr ?_⟩
      change dist u 0 ≤ L + η
      change dist y u ≤ η at hyx
      linarith [dist_triangle u y 0, dist_comm u y, mem_closedBall.mp hy.1.2]
    · exact Or.inr hx
  have hvCount : (V.ncard : ℝ) ≤ (U.ncard : ℝ) * (1 + 8 * η / s) ^ 2 := by
    apply ncard_le_mul_of_subset_biUnion hU _ _ hV
    · exact fun x _ ↦ (similarity_crop_upper (t := t) hc hd hη x).1
    · exact fun x _ ↦ (similarity_crop_upper (t := t) hc hd hη x).2
  have hvUpper : (V.ncard : ℝ) * s ^ 2 ≤ 160 / 361 * L ^ 2 := by
    have hb : s + 8 * η ≤ 1 / (19 * B) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hs, hBη]
    calc
      _ ≤ (U.ncard : ℝ) * (1 + 8 * η / s) ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right hvCount (sq_nonneg s)
      _ = (U.ncard : ℝ) * (s + 8 * η) ^ 2 := by field_simp
      _ ≤ 160 * B ^ 2 * L ^ 2 * (1 / (19 * B)) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have hdel : (f.deleted.card : ℝ) ≤ ((Y ∩ closedBall 0 L).ncard : ℝ) / 4 := by
    have hcost := hf.trans (mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg _))
    unfold CropEdits.cost at hcost
    push_cast at hcost
    linarith [(Nat.cast_nonneg f.inserted.card : (0 : ℝ) ≤ f.inserted.card)]
  have hv : ((Y ∩ closedBall 0 L).ncard : ℝ) ≤ (V.ncard : ℝ) + f.deleted.card := by
    have h := ncard_le_ncard_sdiff_add_ncard (Y ∩ closedBall 0 L) (↑f.deleted : Set ℂ)
    rw [ncard_coe_finset] at h
    exact_mod_cast h
  have hv' : (3 / 4) * ((Y ∩ closedBall 0 L).ncard : ℝ) ≤ (V.ncard : ℝ) := by linarith
  have hcover := similarity_crop_lower (t := t) ht hc hd hSL 0
  have hfrac : L ^ 2 / 2 ≤ (V.ncard : ℝ) * s ^ 2 := by
    have hsq : (9 * L / 10) ^ 2 ≤ (L - s) ^ 2 := by gcongr; linarith
    calc
      _ ≤ (3 / 4) * (9 * L / 10) ^ 2 := by nlinarith [sq_nonneg L]
      _ ≤ (3 / 4) * (L - s) ^ 2 := by gcongr
      _ ≤ (3 / 4) * (((Y ∩ closedBall 0 L).ncard : ℝ) * s ^ 2) := by
        gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  nlinarith only [hfrac, hvUpper, sq_pos_of_pos (show 0 < L by linarith)]

/-- If a match exists after editing, at least one side exceeds its budget as a
fraction of its original crop count. This includes all comparison scales. -/
theorem edit_fraction (hw : Witnesses X p B) (hB : 1 ≤ B) (hL : 22 ≤ L)
    (hshift : ∀ y ∈ closedBall (0 : ℂ) (L - 11), ∃ u : ℂ, dist y u ≤ 1 ∧
      Witnesses ((fun x ↦ x - u) '' X) p B)
    (ht : RhombTiling S) (hc : CommonWindow S) (hd : d ≠ 0) {e f : CropEdits}
    (hm : Matches (e.apply id X) (f.apply id ((fun x ↦ t + d * x) '' S)) L η) :
    α * ((X ∩ closedBall 0 L).ncard : ℝ) < e.cost ∨
      α * ((((fun x ↦ t + d * x) '' S) ∩ closedBall 0 L).ncard : ℝ) < f.cost := by
  by_contra! h
  rcases lt_or_ge (B * ‖d‖) (1 / 20) with hs | hs
  · exact small_similarity (t := t) hw hB hL ht hc hd hs h.1 h.2 hm
  obtain ⟨hη, hη', -⟩ := tolerance_bounds hB
  have hα := (fraction_bounds hB).1
  have hX := (hw.crop_count hB (by linarith : 0 ≤ L) 0).2
  have hY := (similarity_crop_upper (t := t) hc hd (by linarith : 0 ≤ L) 0).2
  have hBL : 1 ≤ B * L := by nlinarith
  have hs' : 1 / ‖d‖ ≤ 20 * B := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hd)]
    linarith
  have hX' : ((X ∩ closedBall 0 L).ncard : ℝ) ≤ 125 * B ^ 2 * L ^ 2 := by
    calc
      _ ≤ _ := hX
      _ ≤ 5 * (5 * B * L) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hY' : ((((fun x ↦ t + d * x) '' S) ∩ closedBall 0 L).ncard : ℝ) ≤
      25921 * B ^ 2 * L ^ 2 := by
    have hb : 8 * L / ‖d‖ ≤ 160 * B * L := by
      have hh := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 8 * L by linarith)
      linear_combination hh
    calc
      _ ≤ _ := hY
      _ ≤ (161 * B * L) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hbudget : (e.cost : ℝ) + f.cost ≤ 26046 * L ^ 2 / 20000000 := by
    calc
      _ ≤ α * (125 * B ^ 2 * L ^ 2) + α * (25921 * B ^ 2 * L ^ 2) :=
        add_le_add (h.1.trans (mul_le_mul_of_nonneg_left hX' hα))
          (h.2.trans (mul_le_mul_of_nonneg_left hY' hα))
      _ = _ := by field_simp; ring
  have hcount := edit_lower_bound_quadratic hL hη (by linarith) (bad_cover hB hshift ht hc hd) hm
  nlinarith only [hbudget, hcount, sq_pos_of_pos (show 0 < L by linarith)]

private theorem matches_after_deleting_bad {Y : Set ℂ} {ε : ℝ}
    (hX : (badSites X Y L ε).Finite) (hY : (badSites Y X L ε).Finite) :
    Matches ((CropEdits.mk hX.toFinset ∅).apply id X)
      ((CropEdits.mk hY.toFinset ∅).apply id Y) L ε := by
  have partner {P Q : Set ℂ} (hP : (badSites P Q L ε).Finite)
      (hQ : (badSites Q P L ε).Finite)
      (x : ℂ) (hx : x ∈ (CropEdits.mk hP.toFinset ∅).apply id P ∩ closedBall 0 L) :
      ∃ y ∈ (CropEdits.mk hQ.toFinset ∅).apply id Q, dist x y ≤ ε := by
    have hx' : x ∈ P \ badSites P Q L ε := by simpa [CropEdits.apply] using hx.1
    have hp : ∃ y ∈ Q, dist x y ≤ ε := by
      by_contra! h
      exact hx'.2 ⟨⟨hx'.1, hx.2⟩, h⟩
    obtain ⟨y, hy, hxy⟩ := hp
    have hb : y ∉ badSites Q P L ε := by
      intro h
      exact (h.2 x hx'.1).not_ge (by simpa only [dist_comm] using hxy)
    exact ⟨y, by simpa [CropEdits.apply] using (show y ∈ Q \ badSites Q P L ε from ⟨hy, hb⟩),
      hxy⟩
  exact matches_iff.mpr ⟨partner hX hY, partner hY hX⟩

/-- On one side, more than the indicated fraction of the original crop
has no partner anywhere in the opposite set. -/
theorem bad_fraction (hw : Witnesses X p B) (hB : 1 ≤ B) (hL : 22 ≤ L)
    (hshift : ∀ y ∈ closedBall (0 : ℂ) (L - 11), ∃ u : ℂ, dist y u ≤ 1 ∧
      Witnesses ((fun x ↦ x - u) '' X) p B)
    (ht : RhombTiling S) (hc : CommonWindow S) (hd : d ≠ 0) :
    let Y := (fun x ↦ t + d * x) '' S
    α * ((X ∩ closedBall 0 L).ncard : ℝ) < (badSites X Y L η).ncard ∨
      α * ((Y ∩ closedBall 0 L).ncard : ℝ) < (badSites Y X L η).ncard := by
  intro Y
  have hX := (hw.crop_count hB (by linarith : 0 ≤ L) 0).1.subset
    (fun _ (hx : _ ∈ badSites X Y L η) ↦ hx.1)
  have hY := (similarity_crop_upper (t := t) hc hd (by linarith : 0 ≤ L) 0).1.subset
    (fun _ (hx : _ ∈ badSites Y X L η) ↦ hx.1)
  simpa only [CropEdits.cost, Finset.card_empty, add_zero, ← ncard_eq_toFinset_card _ hX,
    ← ncard_eq_toFinset_card _ hY] using
    edit_fraction hw hB hL hshift ht hc hd (matches_after_deleting_bad hX hY)

variable {r ρ δ : ℝ}

/-- Restoring the physical coordinates gives precisely the full signed depth
image, with all shorter words included. -/
theorem image_photograph (r : ℝ) (N : ℕ) (z : ℂ) (k : ℕ) :
    (fun x ↦ z + chordScale k * x) '' photograph r N z k =
      {y | ∃ w : List Letter, w.length ≤ N ∧ applyWord 5 r w z = y} := by
  ext y
  constructor
  · rintro ⟨x, ⟨w, hw, he⟩, rfl⟩
    exact ⟨w, hw, he⟩
  · rintro ⟨w, hw, rfl⟩
    let x := (applyWord 5 r w z - z) / chordScale k
    have he : z + chordScale k * x = applyWord 5 r w z := by
      dsimp [x]
      rw [mul_div_cancel₀ _ (chordScale_ne_zero _)]
      ring
    exact ⟨x, ⟨w, hw, he.symm⟩, he⟩

/-- For one chord scale chosen before the seed, every fixed small physical crop
eventually admits the uniform packing and shifted witness bounds. -/
theorem photograph_crop_witnesses (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hr : δ + 3 * ρ < r - criticalRadius 5) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      2 ≤ N * ‖chordScale k‖ ∧ N * ‖chordScale k‖ ≤ 2 * B ∧
      let L := δ / ‖chordScale k‖
      22 ≤ L ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∃ p, Witnesses (photograph r N z k) p B ∧
        ∀ y ∈ closedBall (0 : ℂ) (L - 11), ∃ u : ℂ, dist y u ≤ 1 ∧
          Witnesses ((fun x ↦ x - u) '' photograph r N z k) p B := by
  obtain ⟨B, hB, h⟩ := moving_shifted_witnesses hρ hδ hr
  refine ⟨B, hB, ?_⟩
  filter_upwards [h, eventually_ge_atTop ⌈44 * B / δ⌉₊] with N hN hN'
  obtain ⟨k, hk, hk', hshift⟩ := hN
  have hdepth := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast hN' : (⌈44 * B / δ⌉₊ : ℝ) ≤ N))
  have hh := norm_pos_iff.mpr (chordScale_ne_zero k)
  have hlarge : 22 ≤ δ / ‖chordScale k‖ := by
    apply (le_div_iff₀ hh).mpr
    have hN₀ : 0 < (N : ℝ) := by
      by_contra! hb
      linarith [mul_nonpos_of_nonpos_of_nonneg hb hh.le]
    apply le_of_mul_le_mul_left _ hN₀
    nlinarith only [hk', hdepth]
  refine ⟨k, hk, hk', hlarge, fun z hz ↦ ?_⟩
  obtain ⟨p, hp, hq⟩ := hshift z hz
  exact ⟨p, hp, fun y hy ↦ by simpa [dist_eq_norm] using hq y (by simpa using hy)⟩

/-- The original photograph itself contains quadratically many distinct sites
in the fixed physical crop, uniformly over the allowed moving seeds. -/
theorem photograph_crop_count (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hr : δ + 3 * ρ < r - criticalRadius 5) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      2 ≤ N * ‖chordScale k‖ ∧ N * ‖chordScale k‖ ≤ 2 * B ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ →
        let L := δ / ‖chordScale k‖
        let C := photograph r N z k ∩ closedBall (0 : ℂ) L
        C.Finite ∧ (L - 11) ^ 2 ≤ (C.ncard : ℝ) ∧
          (C.ncard : ℝ) ≤ 5 * (1 + 4 * B * L) ^ 2 := by
  obtain ⟨B, hB, h⟩ := photograph_crop_witnesses hρ hδ hr
  refine ⟨B, hB, h.mono fun N ⟨k, hk, hk', hL, hshift⟩ ↦ ⟨k, hk, hk', ?_⟩⟩
  intro z hz L C
  obtain ⟨p, hw, hshift⟩ := hshift z hz
  obtain ⟨hfin, hupper⟩ := hw.crop_count hB (by linarith : 0 ≤ L) 0
  refine ⟨hfin, ?_, hupper⟩
  have hb := sq_le_ncard_mul_sq_of_cover (c := (0 : ℂ)) hfin
    (show 0 ≤ L - 11 by linarith) (show 0 ≤ (1 : ℝ) by norm_num) ?_
  · simpa using hb
  intro y hy
  obtain ⟨u, hu, hx⟩ := hshift y hy
  have hzero : (0 : ℂ) ∈ (fun x ↦ x - u) '' photograph r N z k := by
    simpa using hx.integers 0
  obtain ⟨x, hx', he⟩ := hzero
  have hxu : x = u := sub_eq_zero.mp he
  subst x
  exact ⟨u, ⟨hx', mem_closedBall.mpr (by
    linarith [dist_triangle u y 0, dist_comm u y, mem_closedBall.mp hy])⟩, hu⟩

/-- The sum of the bad counts is quadratic in normalized crop radius, and
at least one bad count exceeds a uniform fraction of its original crop. -/
theorem photograph_bad_bounds (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hr : δ + 3 * ρ < r - criticalRadius 5) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      2 ≤ N * ‖chordScale k‖ ∧ N * ‖chordScale k‖ ≤ 2 * B ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ S : Set ℂ, RhombTiling S → CommonWindow S →
        ∀ t d : ℂ, d ≠ 0 →
        let X := photograph r N z k
        let Y := (fun x ↦ t + d * x) '' S
        let L := δ / ‖chordScale k‖
        let ε := 1 / (1000000 * B ^ 2)
        let fraction := 1 / (20000000 * B ^ 2)
        L ^ 2 / 484 ≤ ((badSites X Y L ε).ncard : ℝ) + (badSites Y X L ε).ncard ∧
        (fraction * ((X ∩ closedBall 0 L).ncard : ℝ) < (badSites X Y L ε).ncard ∨
          fraction * ((Y ∩ closedBall 0 L).ncard : ℝ) < (badSites Y X L ε).ncard) := by
  obtain ⟨B, hB, h⟩ := photograph_crop_witnesses hρ hδ hr
  refine ⟨B, hB, h.mono fun N ⟨k, hk, hk', hL, hshift⟩ ↦ ⟨k, hk, hk', ?_⟩⟩
  intro z hz S ht hc t d hd X Y L ε fraction
  obtain ⟨p, hw, hshift⟩ := hshift z hz
  refine ⟨?_, bad_fraction (t := t) hw hB hL hshift ht hc hd⟩
  have hL₀ : 0 ≤ L := by linarith
  have h := bad_count (by linarith : 11 ≤ L) (hw.crop_count hB hL₀ 0).1
    (similarity_crop_upper (t := t) hc hd hL₀ 0).1 (bad_cover (t := t) hB hshift ht hc hd)
  refine le_trans ?_ h
  calc
    _ = (L / 2) ^ 2 / 121 := by ring
    _ ≤ _ := by gcongr; linarith

/-- In physical coordinates, editing a full depth photograph to match any
tested Penrose similarity requires quadratically many edits and a uniform
fraction of one original crop. Noise in retained sites can be allowed by
testing a larger crop at the remaining tolerance. -/
theorem photograph_edit_lower_bound (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hr : δ + 3 * ρ < r - criticalRadius 5) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      2 ≤ N * ‖chordScale k‖ ∧ N * ‖chordScale k‖ ≤ 2 * B ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ S : Set ℂ, RhombTiling S → CommonWindow S →
        ∀ t d : ℂ, d ≠ 0 →
        let X := photograph r N z k
        let Y := (fun x ↦ t + d * x) '' S
        let L := δ / ‖chordScale k‖
        let ε := 1 / (1000000 * B ^ 2)
        let fraction := 1 / (20000000 * B ^ 2)
        ∀ (e f : CropEdits) (κ : ℝ) (u v : ℂ → ℂ), 0 ≤ κ → 2 * κ ≤ ε →
          (∀ x, dist x (u x) ≤ κ) → (∀ y, dist y (v y) ≤ κ) →
          Matches (e.apply u X) (f.apply v Y) (L + κ) (ε - 2 * κ) →
          δ ^ 2 * (N : ℝ) ^ 2 / (2304 * B ^ 2) ≤ (e.cost : ℝ) + f.cost ∧
          (fraction * ((X ∩ closedBall 0 L).ncard : ℝ) < e.cost ∨
            fraction * ((Y ∩ closedBall 0 L).ncard : ℝ) < f.cost) := by
  obtain ⟨B, hB, h⟩ := photograph_crop_witnesses hρ hδ hr
  refine ⟨B, hB, h.mono fun N ⟨k, hk, hk', hL, hshift⟩ ↦ ⟨k, hk, hk', ?_⟩⟩
  intro z hz S ht hc t d hd X Y L ε fraction e f κ u v hκ _ hu hv hm
  obtain ⟨p, hw, hshift⟩ := hshift z hz
  have hm' := matches_of_moved hκ hu hv hm
  refine ⟨?_, edit_fraction hw hB hL hshift ht hc hd hm'⟩
  obtain ⟨hη, hη', -⟩ := tolerance_bounds hB
  have hb := bad_cover (t := t) hB hshift ht hc hd
  refine le_trans ?_ (edit_lower_bound_quadratic hL hη (by linarith) hb hm')
  have hB₀ : 0 < B := by linarith
  have hh := norm_pos_iff.mpr (chordScale_ne_zero k)
  have hphys : δ * N / (2 * B) ≤ L := by
    dsimp [L]
    rw [div_le_div_iff₀ (by positivity) hh]
    nlinarith only [mul_le_mul_of_nonneg_left hk' hδ.le]
  calc
    _ = (δ * (N : ℝ) / (2 * B)) ^ 2 / 576 := by ring
    _ ≤ _ := by gcongr

end TDCSG.Five.GoldenPair

end
