/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Attainment

/-!
# The extended ultrametric on endpoints

Forgetting the global action gives an extended pseudoultrametric. A positive gap to
the cost of leaving each point separates endpoints. This holds for finitely many letters
when every zero-cost letter fixes its starting point.
-/

@[expose] public section

open scoped ENNReal
open TDCSG.CriticalRadius

namespace TDCSG.Continuation

namespace System

variable {I X : Type*} [MetricSpace X] (S : System I X)

/-- Cheapest cost in the limit of sending one point to another. -/
noncomputable def endpoint (x y : X) : ℝ≥0∞ :=
  ⨅ w : List I, ⨅ _ : S.run w x = y, ENNReal.ofReal (S.price w x)

variable {x y : X} {t : ℝ≥0∞}

theorem endpoint_lt_iff :
    S.endpoint x y < t ↔ ∃ w, S.run w x = y ∧ ENNReal.ofReal (S.price w x) < t := by
  simp only [endpoint, iInf_lt_iff, exists_prop]

theorem endpoint_lt_iff_radius :
    S.endpoint x y < t ↔ ∃ g, S.radius g x < t ∧ g x = y := by
  simp only [endpoint_lt_iff, radius_lt_iff_exists]
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact ⟨_, ⟨w, rfl, hw⟩, rfl⟩
  · rintro ⟨_, ⟨w, rfl, hw⟩, rfl⟩
    exact ⟨w, rfl, hw⟩

theorem endpoint_le_radius (g : X → X) (x : X) : S.endpoint x (g x) ≤ S.radius g x :=
  le_of_forall_gt fun _ ht ↦ S.endpoint_lt_iff_radius.mpr ⟨g, ht, rfl⟩

@[simp] theorem endpoint_self (x : X) : S.endpoint x x = 0 :=
  nonpos_iff_eq_zero.mp ((S.endpoint_le_radius id x).trans_eq (S.radius_id x))

theorem endpoint_comm (x y : X) : S.endpoint x y = S.endpoint y x := by
  suffices ∀ a b, S.endpoint b a ≤ S.endpoint a b from le_antisymm (this y x) (this x y)
  intro a b
  apply le_of_forall_gt
  intro c hc
  obtain ⟨w, rfl, hw⟩ := S.endpoint_lt_iff.mp hc
  exact S.endpoint_lt_iff.mpr ⟨_, S.run_reverse w a, by rwa [S.price_reverse]⟩

theorem endpoint_strong_triangle (x y z : X) :
    S.endpoint x z ≤ max (S.endpoint x y) (S.endpoint y z) := by
  apply le_of_forall_gt
  intro c hc
  obtain ⟨f, hf, rfl⟩ := S.endpoint_lt_iff_radius.mp (max_lt_iff.mp hc).1
  obtain ⟨g, hg, rfl⟩ := S.endpoint_lt_iff_radius.mp (max_lt_iff.mp hc).2
  exact (S.endpoint_le_radius (g ∘ f) x).trans_lt
    ((S.radius_comp_le g f x).trans_lt (max_lt hf hg))

theorem endpoint_eq_zero_iff_of_gap
    (h : ∃ δ > 0, ∀ i, S.cost i x < δ → S.act i x = x) :
    S.endpoint x y = 0 ↔ x = y := by
  refine ⟨fun he ↦ ?_, by rintro rfl; exact S.endpoint_self _⟩
  obtain ⟨δ, hδ, hfix⟩ := h
  obtain ⟨w, rfl, hw⟩ := S.endpoint_lt_iff.mp (he.trans_lt (ENNReal.ofReal_pos.mpr hδ))
  have hp := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hw
  clear hw he
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [price, max_lt_iff] at hp
    have he := hfix i hp.1
    rw [run, he]
    exact ih (he ▸ hp.2)

theorem endpoint_eq_zero_iff [Finite I] (h : ∀ i, S.cost i x = 0 → S.act i x = x) :
    S.endpoint x y = 0 ↔ x = y := by
  apply S.endpoint_eq_zero_iff_of_gap
  by_cases hm : {i | S.act i x ≠ x}.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ (fun i ↦ S.cost i x)
      (Set.toFinite _) hm
    refine ⟨_, lt_of_le_of_ne (S.cost_nonneg i x) (fun he ↦ hi (h i he.symm)), ?_⟩
    exact fun j hj ↦ by_contra fun hne ↦ hj.not_ge (hmin j hne)
  · exact ⟨1, one_pos, fun i _ ↦ by_contra fun hne ↦ hm ⟨i, hne⟩⟩

end System

/-- Strict orbits are the open balls of the extended endpoint ultrametric. -/
theorem mem_strictOrbit_iff_endpoint_lt {n : ℕ} {r : ℝ} {x y : ℂ} (hn : n ≠ 0) (hr : 0 < r) :
    y ∈ strictOrbit n r x ↔ (disks n).endpoint x y < ENNReal.ofReal r := by
  rw [System.endpoint_lt_iff_radius]
  exact mem_strictOrbit_iff_radius_lt hn hr

theorem endpoint_disks_eq_zero_iff (n : ℕ) (x y : ℂ) :
    (disks n).endpoint x y = 0 ↔ x = y := by
  let : Finite Letter := Set.finite_univ_iff.mp (by
    refine (Set.finite_singleton Letter.bInv |>.insert Letter.b |>.insert Letter.aInv
      |>.insert Letter.a).subset ?_
    rintro (_ | _ | _ | _) _ <;> simp)
  apply System.endpoint_eq_zero_iff
  intro l h
  change dist x l.center = 0 at h
  rw [dist_eq_zero.mp h]
  simp [disks, Letter.glob]

end TDCSG.Continuation

end
