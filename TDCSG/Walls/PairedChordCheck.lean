/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedChordBasic
import TDCSG.CriticalRadius.Five

/-!
# Certifying actual words on a sheet interval

For an idle letter we certify that the final endpoint `q` is strictly outside
and the extrapolation `5q - 4p` is inside. If any point between `p` and `q`
were inside, convexity would put `q` inside too.
-/

@[expose] public section

open Metric Set
open scoped goldenRatio

namespace TDCSG.Five.Label.PairedChord

open Cyc CriticalRadius Suspension

local notation "R" => criticalRadius 5

/-- A sufficient test for strict exclusion with squared margin at least `1/4`. -/
def outside (c q : Cyc) : Bool :=
  let y := mul (q - c) (conj (q - c))
  decide (y.c1 = 0) && decide (y.c3 = y.c2) &&
    nonnegCheck (4 * (y.c0 - 3) - 1) (-4 * (y.c2 + 1))

private theorem outside_sound {c q : Cyc} (h : outside c q = true) :
    embed q ∉ closedBall (embed c) R := by
  simp only [outside, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₃⟩, hn⟩ := h
  have he := nonneg_of_nonnegCheck hn
  push_cast at he
  rw [mem_closedBall, dist_eq_norm, ← embed_sub, criticalRadius_five, not_le]
  rw [← Real.sqrt_sq (norm_nonneg (embed (q - c)))]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [norm_embed_sq h₁ h₃]
  linarith

private theorem inside_sound {l : Letter} {p : Cyc}
    (h : memCheckAt 3 1 (center l) p = true) : embed p ∈ closedBall l.center R := by
  rw [← embed_center]
  exact mem_closedBall_of_memCheckAt h (by rw [criticalRadius_five]; simp)

private theorem idle {l : Letter} {p q : Cyc} (hq : outside (center l) q = true)
    (he : memCheckAt 3 1 (center l) ((5 : ℤ) • q - (4 : ℤ) • p) = true)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    l.perm 5 R (embed p + s * (embed q - embed p)) = embed p + s * (embed q - embed p) := by
  have hnot : embed p + s * (embed q - embed p) ∉ closedBall l.center R := by
    intro h
    have ht : (1 - s) / (5 - s) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.2]),
        (div_le_one (by linarith [hs.2])).2 (by linarith)⟩
    have hm := (convex_closedBall _ _).add_smul_sub_mem h (inside_sound he) ht
    apply outside_sound hq
    rw [embed_center]
    convert hm using 1
    rw [Complex.real_smul, embed_sub, embed_smul, embed_smul]
    push_cast
    have hn : (5 : ℂ) - s ≠ 0 := by exact_mod_cast (show (5 : ℝ) - s ≠ 0 by linarith [hs.2])
    field_simp
    ring
  have hfix : diskPerm 5 l.center R (embed p + s * (embed q - embed p)) =
      embed p + s * (embed q - embed p) := diskRotation_of_notMem hnot
  cases l
  · exact hfix
  · exact Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
  · exact hfix
  · exact Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm

/-- Track both endpoints, rejecting a letter unless its action is certified
uniform on the current closed interval. -/
def check (u v : Cyc) : List Letter → Cyc → Cyc → Bool
  | [], p, q => decide (p = u ∧ q = v)
  | l :: w, p, q =>
    if memCheckAt 3 1 (center l) p && memCheckAt 3 1 (center l) q then
      check u v w (pentagon.step l p) (pentagon.step l q)
    else
      outside (center l) q && memCheckAt 3 1 (center l) ((5 : ℤ) • q - (4 : ℤ) • p) &&
        check u v w p q

private theorem check_sound {w : List Letter} {p q u v : Cyc}
    (h : check u v w p q = true) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    applyWord 5 R w (embed p + s * (embed q - embed p)) =
      embed u + s * (embed v - embed u) := by
  induction w generalizing p q with
  | nil =>
    simp only [check, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons l w ih =>
    rw [check] at h
    rw [applyWord]
    split at h
    next hm =>
      obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hm
      have hm := (convex_closedBall _ _).add_smul_sub_mem (inside_sound hp) (inside_sound hq) hs
      rw [Complex.real_smul] at hm
      rw [Letter.perm_apply_of_mem hm, Letter.glob_affine, ← pentagon_isSound.embed_step,
        ← pentagon_isSound.embed_step]
      exact ih h
    next =>
      simp only [Bool.and_eq_true] at h
      rw [idle h.1.1 h.1.2 hs]
      exact ih h.2

/-- Signed second sheet, evaluated in the integer model. -/
def site (k p q : ℤ) : Cyc := k • pentagon.run [.bInv, .bInv] (chordPt p q)

private theorem embed_site (k p q : ℤ) :
    embed (site k p q) = k * sheet 2 (p + q * φ) := by
  rw [site, embed_smul, pentagon_isSound.embed_run, embed_chordPt]
  simp [globalWord, Letter.glob, Letter.factor, Letter.center, rightCenter, sheet,
    Chord.point, fiveChord, zeta, Complex.real_smul, pow_two, mul_assoc]

/-- The check proves a translation at every parameter in a closed interval. -/
theorem apply_of_check {w : List Letter} {k p q a b i j : ℤ}
    (h : check (site k (p + i) (q + j)) (site k (a + i) (b + j)) w
      (site k p q) (site k a b) = true)
    (hlt : (p + q * φ : ℝ) < a + b * φ) {t : ℝ} (ht : t ∈ Icc (p + q * φ) (a + b * φ)) :
    applyWord 5 R w (k * sheet 2 t) = k * sheet 2 (t + (i + j * φ)) := by
  let s := (t - (p + q * φ)) / (a + b * φ - (p + q * φ))
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le),
    (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [ht.2])⟩
  have he : t = (p + q * φ) + s * (a + b * φ - (p + q * φ)) := by
    rw [show s * _ = t - (p + q * φ) from div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    ring
  have hh := check_sound h hs
  simp only [embed_site] at hh
  rw [he]
  convert hh using 2 <;>
    simp only [sheet, Chord.point, Complex.real_smul] <;> push_cast <;> ring

end TDCSG.Five.Label.PairedChord

end
