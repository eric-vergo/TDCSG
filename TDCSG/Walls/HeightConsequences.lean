/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.Height
public import TDCSG.Walls.SpinKLAnnulus
public import TDCSG.Walls.PairGeneralInfinite

/-! # Consequences of the equal-order height bound for one-register codes -/

public section

open TDCSG.Supercritical

namespace TDCSG.SpinKL

variable {n : ℕ} {r : ℝ} {ι : Type*} [Nontrivial ι]

/-- At every equal order from eight on, a spin code exists exactly below radius two. -/
theorem existsCode_iff_of_eight_le (hn : 8 ≤ n) (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by omega : n ≠ 0) hr ↔ r < 2 :=
  existsCode_iff_of_overlapSuperRadius_lt_two (admissible_of_seven_le (by omega) (by omega))
    (overlapSuperRadius_lt_two_of_eight_le hn) hr e

/-- For an alphabet embedding into the plane, the one-register spin threshold is
exact at every admissible equal order and excludes a code at equality. -/
theorem existsCode_iff_of_admissible_equal (h : Admissible n n) (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by have := h.left_le; omega : n ≠ 0) hr ↔ r < superRadius n n := by
  rcases h.eq_five_or_eq_seven_or_eight_le with rfl | rfl | hn
  · exact existsCode_iff_five hr e
  · exact existsCode_iff_seven hr e
  · rw [superRadius_eq_two_of_eight_le hn]
    exact existsCode_iff_of_eight_le hn hr e

end TDCSG.SpinKL

namespace TDCSG.PermutationKL

variable {n : ℕ} {r : ℝ} {ι : Type*}

/-- A phase-free code exists below radius two at every equal order from eight on. -/
theorem existsCode_of_eight_le (hn : 8 ≤ n) (hr : 0 < r) (hlt : r < 2) (e : ι ↪ ℂ) :
    ExistsCode ι n n r :=
  existsCode_of_lt_superRadius (admissible_of_seven_le (by omega) (by omega)) hr
    ((superRadius_eq_two_of_eight_le hn).symm ▸ hlt) e

/-- Radius `4900` suffices for the phase-free obstruction at every equal order from eight on. -/
theorem not_existsCode_of_eight_le (hn : 8 ≤ n) (hr : 4900 ≤ r) [Nontrivial ι] :
    ¬ ExistsCode ι n n r := by
  apply not_existsCode_of_large_radius ι (admissible_of_seven_le (by omega) (by omega))
  rw [superRadius_eq_two_of_eight_le hn]
  have hc : ⌈(4 : ℝ) * (2 + 10)⌉₊ = 48 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  rw [hc]
  norm_num
  exact hr

end TDCSG.PermutationKL
