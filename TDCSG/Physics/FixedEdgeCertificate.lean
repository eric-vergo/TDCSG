/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.FixedEdgePattern

/-!
# Excluding the 35 other colourings

Each base-nine numeral gives one vertex followed by three potentials on
the nine vertices, least significant digit first. Only the point value
and the edge equalities matter. The entry at (0,0) is unused.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.FixedEdge

open TorsionGraph TorsionSigned Tetrahedron.Colour DoublingTensor
open Tetrahedron (Colour)

private def table : List ℕ :=
  [0, 35225623958003865186274385, 177644149892738317834113392,
   295141924975793570695537694, 232599385743784580084807609, 239627641865826180342833,
   13659388007129274348234494, 33068975771189696673254894, 232599386362717927801265201,
   239627642482652286425201, 175248242520485947603012574, 179082051571688934144788972,
   38767228911653459856782642, 6564, 64610941821648969881306195,
   6564, 38766572397718670782626659, 64610832402659838368942612,
   21566852214941175123198401, 21566851596624650804599841, 53258829941032828207181,
   232634453799401497068949187, 53258791002375438878435, 58158613468207122478317908,
   33033770686520835890205815, 20111360156803201195308968, 232599385688735287047698630,
   239628186577684524617846, 135682979105957359294613096, 258842709017386253738305973,
   21566851540958531992956137, 21566852140719683374340129, 129248486424656763695378423,
   297334025306468295180030998, 129248485997689526643806696, 265339242575591244451933166]

private def code (b c : Fin 6) : ℕ := table[6 * b.val + c.val]?.getD 0

private def point (n : ℕ) : Vertex 2 :=
  (Fin.ofNat 3 (n / 3), Fin.ofNat 3 n)

private def offset : Colour → ℕ
  | row => 1
  | column => 10
  | difference => 19

private def potential (n : ℕ) (k : Colour) (v : Vertex 2) : ZMod 7 :=
  ((n / 9 ^ (offset k + 3 * v.1.val + v.2.val) % 9 : ℕ) : ZMod 7)

private theorem check : ∀ b c : Fin 6, b ≠ 0 ∨ c ≠ 0 →
    let f := potential (code b c)
    (∀ e, f (pattern b c e) (wiring e).1 = f (pattern b c e) (wiring e).2) ∧
    (∀ v, f row v + f column v + f difference v = if v = point (code b c) then 1 else 0) := by
  decide +kernel

variable {H : Type*} [Fintype H] [Nonempty H]

/-- Every normalized pattern except the original has zero coefficient. -/
theorem excluded (b c : Fin 6) (h : b ≠ 0 ∨ c ≠ 0) : coeff wiring H (pattern b c) = 0 := by
  by_contra hn
  obtain ⟨he, hp⟩ := check b c h
  exact no_point (sizes 2).1 hn _ _ he hp

/-- Every contributing colouring is a permutation of the original one. -/
theorem rigidity {t : Edge 2 → Colour} (ht : coeff wiring H t ≠ 0) :
    ∃ σ : Equiv.Perm Colour, t = σ ∘ original := by
  obtain ⟨σ, b, c, rfl⟩ := candidates ht
  rw [coeff_perm] at ht
  have h : b = 0 ∧ c = 0 := by
    by_contra! hn
    exact ht (excluded b c (or_iff_not_imp_left.mpr fun h => hn (not_not.mp h)))
  exact ⟨σ, by rw [h.1, h.2, pattern_zero]⟩

end TDCSG.Physics.FixedEdge
