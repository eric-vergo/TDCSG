/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermMotion
public import TDCSG.Continuation.Radius

/-!
# Strict motions and the radius of a global map

The strict motion arrows at a point are indexed without repetition by the global maps
whose realization radius there is strictly below the disk radius.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x y : ℂ} {g : ℂ → ℂ}

theorem Motion.active (a : Motion n r x y) (hn : n ≠ 0) : ∃ s < r, Active n s a.act x := by
  obtain ⟨s, hs, ha⟩ := a.legal
  have h : a.act = fun z ↦ a.slope * z + (y - a.slope * x) := by
    funext z
    unfold Motion.act
    ring
  rw [h]
  exact ⟨_, hs, (active_iff_reachableFrame hn).mpr ha⟩

theorem Motion.act_injective : Function.Injective (Motion.act (n := n) (r := r) (x := x)
    (y := y)) := by
  intro a b h
  exact Motion.ext (by simpa [Motion.act] using congrFun h (x + 1))

theorem strict_active_iff_motion (hn : n ≠ 0) :
    (∃ s < r, Active n s g x) ↔ ∃ a : Motion n r x (g x), a.act = g := by
  constructor
  · rintro ⟨s, hs, w, rfl, hw⟩
    obtain ⟨u, b, hu, he⟩ := Family.exists_reachableFrame_of_wordValid hn hw
    refine ⟨⟨u, s, hs, by simpa [he] using hu⟩, ?_⟩
    funext z
    simp only [Motion.act, he]
    ring
  · rintro ⟨a, ha⟩
    exact ha ▸ a.active hn

theorem radius_lt_iff_motion (hn : n ≠ 0) (hr : 0 < r) :
    radius n g x < ENNReal.ofReal r ↔ ∃ a : Motion n r x (g x), a.act = g :=
  (radius_lt_iff hr).trans (strict_active_iff_motion hn)

end TDCSG.Continuation
