/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TDCSG.CriticalRadius.Basic
import TDCSG.Family.RepeatWord

/-!
# Finite covers by translation words

A finite collection of words realizes a translation on a set if each point has a valid word
in the collection. A split chord requires two such covers for collinear translations with
irrational ratio, each covering the segment from the common seed to the other's endpoint.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Family

/-- At most `M` words realize translation by `d` on `S` at radius `r`. -/
def HasWordCover (n : ℕ) (r : ℝ) (M : ℕ) (S : Set ℂ) (d : ℂ) : Prop :=
  ∃ W : Finset (List Letter), W.card ≤ M ∧ ∀ x ∈ S, ∃ w ∈ W,
    (∀ z, globalWord n w z = z + d) ∧ WordValid n r w x x

/-- Two positively collinear translations with irrational ratio each admit a cover of size
at most `M` on the other's segment from a common seed. Their total norm is at least `ε`. -/
def HasSplitChord (n : ℕ) (r : ℝ) (M : ℕ) (ε : ℝ) : Prop :=
  ∃ p u v : ℂ, u ≠ 0 ∧ (∃ a : ℝ, 0 < a ∧ Irrational a ∧ v = a • u) ∧
    ε ≤ ‖u‖ + ‖v‖ ∧ HasWordCover n r M (segment ℝ p (p + v)) u ∧
      HasWordCover n r M (segment ℝ p (p + u)) v

/-- A word valid at the endpoints of a segment is valid at every point of it. -/
theorem wordValid_self_of_mem_segment {n : ℕ} {r : ℝ} {w : List Letter} {p q z : ℂ}
    (hw : WordValid n r w p q) (hz : z ∈ segment ℝ p q) : WordValid n r w z z := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  change WordValid n r w (p + t • (q - p)) (p + t • (q - p))
  induction w generalizing p q with
  | nil => trivial
  | cons l w ih =>
    have hm := (convex_closedBall l.center r).add_smul_sub_mem hw.1 hw.2.1 ht
    refine ⟨hm, hm, ?_⟩
    rw [Complex.real_smul, Letter.glob_affine, ← Complex.real_smul]
    exact ih hw.2.2

/-- The same words cover the set at a larger radius. -/
theorem HasWordCover.mono {n M : ℕ} {r r' : ℝ} {S : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (hr : r ≤ r') : HasWordCover n r' M S d := by
  obtain ⟨W, hW, hcover⟩ := h
  refine ⟨W, hW, fun x hx ↦ ?_⟩
  obtain ⟨w, hw, hglob, hvalid⟩ := hcover x hx
  exact ⟨w, hw, hglob, hvalid.mono hr⟩

/-- A cover with a given word bound also satisfies any larger word bound. -/
theorem HasWordCover.mono_card {n M M' : ℕ} {r : ℝ} {S : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (hM : M ≤ M') : HasWordCover n r M' S d := by
  obtain ⟨W, hW, hcover⟩ := h
  exact ⟨W, hW.trans hM, hcover⟩

/-- Translating the set preserves the cover after enlarging the radius by the norm of the
translation vector. -/
theorem HasWordCover.add {n M : ℕ} {r : ℝ} {S : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (x : ℂ) :
    HasWordCover n (r + ‖x‖) M ((fun z : ℂ ↦ z + x) '' S) d := by
  obtain ⟨W, hW, hcover⟩ := h
  refine ⟨W, hW, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hglob, hvalid⟩ := hcover z hz
  exact ⟨w, hw, hglob, wordValid_add hvalid⟩

/-- A split chord remains valid at larger radii. -/
theorem HasSplitChord.mono {n M : ℕ} {r r' ε : ℝ} (h : HasSplitChord n r M ε)
    (hr : r ≤ r') : HasSplitChord n r' M ε := by
  obtain ⟨p, u, v, hu, hratio, hwidth, hU, hV⟩ := h
  exact ⟨p, u, v, hu, hratio, hwidth, hU.mono hr, hV.mono hr⟩

/-- A split chord remains valid with a larger word bound. -/
theorem HasSplitChord.mono_card {n M M' : ℕ} {r ε : ℝ} (h : HasSplitChord n r M ε)
    (hM : M ≤ M') : HasSplitChord n r M' ε := by
  obtain ⟨p, u, v, hu, hratio, hwidth, hU, hV⟩ := h
  exact ⟨p, u, v, hu, hratio, hwidth, hU.mono_card hM, hV.mono_card hM⟩

end TDCSG.Family

end
