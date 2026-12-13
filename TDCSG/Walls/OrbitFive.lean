/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Orbit
public import TDCSG.Physics.CloudGlobal

/-!
# Fivefold exterior orbits

Each mobile orbit is the union of five cyclotomic cosets restricted to mobile points.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Five

namespace TDCSG.Exterior

open Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton TDCSG.Five.zeta : Set ℂ)

/-- Five phase classes suffice for every real radius. They may coincide. -/
theorem mem_orbit_five_iff {r : ℝ} {x y : ℂ} (hx : Mobile r x) :
    y ∈ orbit 5 r x ↔ Mobile r y ∧
      ∃ i : Fin 5, ∃ a ∈ O, y = TDCSG.Five.zeta ^ (i : ℕ) * (x + 1) - 1 + 2 * E * a := by
  rw [mem_orbit_iff (by decide) hx]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨k, a, ha, he⟩ := globalWord_form w
    exact ⟨⟨k % 5, Nat.mod_lt _ (by decide)⟩, a, ha, by simpa only [zeta_pow_mod] using he x⟩
  · rintro ⟨i, a, ha, rfl⟩
    obtain ⟨w, hw⟩ := exists_globalWord_form i.val ha
    exact ⟨w, hw x⟩

end TDCSG.Exterior

end
