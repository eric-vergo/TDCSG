/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic

/-! # Avoiding a forbidden set at every prefix of a signed disk word -/

@[expose] public section

namespace TDCSG.ThinWall

variable {n : ℕ} {r : ℝ} {D : Set ℂ} {x : ℂ} {w : List Letter}

/-- Safety includes the empty and full prefixes, using the actual disk permutations. -/
def Safe (n : ℕ) (r : ℝ) (D : Set ℂ) (x : ℂ) (w : List Letter) : Prop :=
  ∀ u : List Letter, u <+: w → applyWord n r u x ∉ D

/-- The surviving component based at `x`, empty if the anchor itself was removed. -/
def component (n : ℕ) (r : ℝ) (D : Set ℂ) (x : ℂ) : Set ℂ :=
  {y | ∃ w, Safe n r D x w ∧ applyWord n r w x = y}

theorem Safe.start (h : Safe n r D x w) : x ∉ D := h [] ⟨w, rfl⟩

theorem Safe.finish (h : Safe n r D x w) : applyWord n r w x ∉ D := h w (List.prefix_refl w)

theorem Safe.tail {l : Letter} (h : Safe n r D x (l :: w)) :
    Safe n r D (l.perm n r x) w := by
  rintro u ⟨v, rfl⟩
  exact h (l :: u) ⟨v, rfl⟩

theorem component_subset : component n r D x ⊆ orbit n n r r x \ D := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨applyWord_mem_orbit w (mem_orbit_self _ _ _ _ _), hw.finish⟩

@[simp] theorem mem_component_self : x ∈ component n r D x ↔ x ∉ D :=
  ⟨fun h ↦ (component_subset h).2, fun h ↦ ⟨[], by simpa [Safe, applyWord], rfl⟩⟩

end TDCSG.ThinWall
