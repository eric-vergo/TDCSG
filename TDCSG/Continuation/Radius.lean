/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Cost
public import TDCSG.Family.FrameReturn

/-!
# Continuation radii of global motions

The infimum ranges over words implementing an entire transformation. In particular a
nonidentity rotation about the seed is distinct from the empty word. Unrepresented maps
have infinite radius. Strict inequalities always have witnesses.
-/

@[expose] public section

open scoped ENNReal
open TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Continuation

namespace System

variable {I X : Type*} [MetricSpace X] (S : System I X)

/-- Infimum of all costs for a specified global action. -/
noncomputable def radius (g : X → X) (x : X) : ℝ≥0∞ :=
  ⨅ w : List I, ⨅ _ : S.run w = g, ENNReal.ofReal (S.price w x)

variable {g f : X → X} {x : X} {r : ℝ} {t : ℝ≥0∞}

theorem radius_le_price (w : List I) (x : X) :
    S.radius (S.run w) x ≤ ENNReal.ofReal (S.price w x) :=
  by
    unfold radius
    exact iInf_le_of_le w (iInf_le_of_le rfl le_rfl)

theorem radius_lt_iff_exists :
    S.radius g x < t ↔ ∃ w, S.run w = g ∧ ENNReal.ofReal (S.price w x) < t := by
  simp only [radius, iInf_lt_iff, exists_prop]

theorem radius_lt_ofReal_iff (hr : 0 < r) :
    S.radius g x < ENNReal.ofReal r ↔ ∃ w, S.run w = g ∧ S.price w x < r := by
  simp only [radius_lt_iff_exists, ENNReal.ofReal_lt_ofReal_iff hr]

theorem radius_lt_top_iff : S.radius g x < ∞ ↔ ∃ w, S.run w = g := by
  simp [radius_lt_iff_exists]

@[simp] theorem radius_id (x : X) : S.radius id x = 0 :=
  nonpos_iff_eq_zero.mp ((S.radius_le_price [] x).trans_eq ENNReal.ofReal_zero)

theorem radius_comp_le (f g : X → X) (x : X) :
    S.radius (f ∘ g) x ≤ max (S.radius g x) (S.radius f (g x)) := by
  apply le_of_forall_gt
  intro c hc
  obtain ⟨w, rfl, hw⟩ := S.radius_lt_iff_exists.mp (max_lt_iff.mp hc).1
  obtain ⟨v, rfl, hv⟩ := S.radius_lt_iff_exists.mp (max_lt_iff.mp hc).2
  refine S.radius_lt_iff_exists.mpr ⟨w ++ v, funext (S.run_append w v), ?_⟩
  rw [S.price_append, ENNReal.ofReal_max]
  exact max_lt hw hv

private theorem radius_inv_le (h : Function.RightInverse f g) (x : X) :
    S.radius f (g x) ≤ S.radius g x := by
  refine le_iInf₂ fun w hw ↦ ?_
  subst g
  have he : S.run (w.reverse.map S.back) = f :=
    funext fun y ↦ by rw [← h y, S.run_reverse, h]
  rw [← he, ← S.price_reverse w x]
  exact S.radius_le_price _ _

theorem radius_inv (h : Function.LeftInverse f g) (h' : Function.RightInverse f g) (x : X) :
    S.radius f (g x) = S.radius g x := by
  refine le_antisymm (S.radius_inv_le h' x) ?_
  simpa only [h x] using S.radius_inv_le h (g x)

theorem radius_le_add_dist (h : ∀ i, LipschitzWith 1 (S.cost i)) (g : X → X) (x y : X) :
    S.radius g x ≤ S.radius g y + ENNReal.ofReal (dist x y) := by
  simp only [radius, ENNReal.iInf_add]
  refine le_iInf₂ fun w hw ↦ ?_
  subst g
  refine (S.radius_le_price w x).trans ?_
  rw [← ENNReal.ofReal_add (S.price_nonneg w y) dist_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have hd := (S.lipschitzWith_price h w).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
  linarith [(le_abs_self _).trans hd]

/-- For a represented motion the real-valued radius is 1-Lipschitz. -/
theorem lipschitzWith_radius (h : ∀ i, LipschitzWith 1 (S.cost i)) (hg : ∃ w, S.run w = g) :
    LipschitzWith 1 (fun x ↦ (S.radius g x).toReal) := by
  have hb (x : X) : S.radius g x ≠ ∞ := (S.radius_lt_top_iff.mpr hg).ne
  have hi (x y : X) : (S.radius g x).toReal ≤ (S.radius g y).toReal + dist x y := by
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb y, ENNReal.ofReal_ne_top⟩)
      (S.radius_le_add_dist h g x y)
    rwa [ENNReal.toReal_add (hb y) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg] at hm
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor <;> linarith [hi x y, hi y x, dist_comm x y]

end System

/-- The cost of a motion as a map on the entire plane. -/
noncomputable def radius (n : ℕ) (g : ℂ → ℂ) (x : ℂ) : ℝ≥0∞ := (disks n).radius g x

/-- A global motion realized by a word active at the seed. -/
def Active (n : ℕ) (r : ℝ) (g : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ w, globalWord n w = g ∧ WordValid n r w x x

variable {n : ℕ} {r : ℝ} {x u b : ℂ} {g f : ℂ → ℂ}

theorem radius_eq_iInf (n : ℕ) (g : ℂ → ℂ) (x : ℂ) :
    radius n g x =
      ⨅ w : List Letter, ⨅ _ : globalWord n w = g, ENNReal.ofReal (wordCost n w x) := by
  simp only [radius, System.radius, run_disks, wordCost]

theorem radius_le_wordCost (n : ℕ) (w : List Letter) (x : ℂ) :
    radius n (globalWord n w) x ≤ ENNReal.ofReal (wordCost n w x) := by
  rw [radius_eq_iInf]
  exact iInf_le_of_le w (iInf_le_of_le rfl le_rfl)

theorem radius_lt_top_iff : radius n g x < ∞ ↔ ∃ w, globalWord n w = g := by
  simp only [radius, System.radius_lt_top_iff, run_disks]

@[simp] theorem radius_id (n : ℕ) (x : ℂ) : radius n id x = 0 := (disks n).radius_id x

theorem radius_comp_le (n : ℕ) (f g : ℂ → ℂ) (x : ℂ) :
    radius n (f ∘ g) x ≤ max (radius n g x) (radius n f (g x)) :=
  (disks n).radius_comp_le f g x

theorem radius_inv (h : Function.LeftInverse f g) (h' : Function.RightInverse f g) (n : ℕ)
    (x : ℂ) : radius n f (g x) = radius n g x := (disks n).radius_inv h h' x

theorem radius_le_add_dist (n : ℕ) (g : ℂ → ℂ) (x y : ℂ) :
    radius n g x ≤ radius n g y + ENNReal.ofReal (dist x y) :=
  (disks n).radius_le_add_dist (fun l ↦ LipschitzWith.dist_left l.center) g x y

theorem lipschitzWith_radius (hg : ∃ w, globalWord n w = g) :
    LipschitzWith 1 (fun x ↦ (radius n g x).toReal) :=
  (disks n).lipschitzWith_radius (fun l ↦ LipschitzWith.dist_left l.center)
    (by simpa only [run_disks] using hg)

theorem Active.radius_le (ha : Active n r g x) : radius n g x ≤ ENNReal.ofReal r := by
  obtain ⟨w, rfl, hw⟩ := ha
  refine (radius_le_wordCost n w x).trans ?_
  have h := (wordCost_le_iff (le_max_left 0 r)).mpr (WordValid.mono (le_max_right 0 r) hw)
  simpa using ENNReal.ofReal_le_ofReal h

theorem radius_lt_iff (hr : 0 < r) :
    radius n g x < ENNReal.ofReal r ↔ ∃ s < r, Active n s g x := by
  constructor
  · intro h
    obtain ⟨w, he, hw⟩ := ((disks n).radius_lt_ofReal_iff hr).mp h
    rw [run_disks] at he
    exact ⟨_, hw, w, he, (wordCost_le_iff (wordCost_nonneg n w x)).mp le_rfl⟩
  · rintro ⟨s, hs, ha⟩
    exact ha.radius_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hs)

theorem active_iff_reachableFrame (hn : n ≠ 0) :
    Active n r (fun z ↦ u * z + b) x ↔ ReachableFrame n r x (u, b) := by
  constructor
  · rintro ⟨w, he, hw⟩
    obtain ⟨a, c, hf, ha⟩ := exists_reachableFrame_of_wordValid hn hw
    rw [he] at ha
    have hb : b = c := by simpa using ha 0
    have hu : u = a := by simpa [hb] using ha 1
    rwa [hu, hb]
  · intro hf
    obtain ⟨w, hw, he, -⟩ := exists_word_of_reachableFrame hf
    exact ⟨w, funext he, hw⟩

end TDCSG.Continuation

end
