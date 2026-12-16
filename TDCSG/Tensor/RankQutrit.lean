/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CapacitySynthesis
public import TDCSG.Tensor.RankGapsFive
public import TDCSG.Tensor.RankQutritReads
public import TDCSG.Tensor.RankQutritSupport

/-! # The rank cost of attaining the singleton erasure bound -/

@[expose] public section

open TDCSG.Tiling TDCSG.Tiling.SwitchCode TDCSG.Walls.SwitchTable

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

open RankGaps

variable {m k q : ℕ} {z : Fin m × Site → ℂ}

/-- For the same affine placement, a code of dimension at least two
attaining the width bound forces at least one labelled read per bit.
Even an incomplete menu, ties and repeated queries are allowed. -/
theorem Encodes.read_lower (hc : Encodes z k) (hk : 2 ≤ k) (hm : m = 2 * k)
    (hr : Resolves z q) : m ≤ q := by
  by_cases h : k = 2
  · have h4 : m = 4 := by omega
    subst k m
    by_contra! hlt
    obtain ⟨U, -, hu⟩ := resolves_iff.mp (hr.mono (r := 3) (by omega) (by decide))
    exact four_cube U hu
  have : NeZero m := ⟨by omega⟩
  obtain ⟨V, hv, hs, hd⟩ := hc
  obtain ⟨e, v, hw⟩ := exists_covering_walk (by omega) z
  obtain ⟨d, he⟩ := walk_directed e v
  have H : Optimal (fun x ↦ walk e v x.val) d V :=
    ⟨he, fun i w hi ↦ (hw w (hs i w hi)).imp fun _ h' ↦ h'.symm, hv, hd, by omega, hm⟩
  obtain ⟨U, d', hU, heq, -, hp⟩ := H.paired
  obtain ⟨W, hW, hsep⟩ := resolves_iff.mp hr
  have hh (i : Fin q) : W i ∈ Set.range U := by
    rw [← heq]
    exact (hw _ (hW i)).imp fun _ h' ↦ h'.symm
  choose f hf using hh
  have hf' : U ∘ f = W := funext hf
  exact paired_reads hU.directed (even_iff_two_dvd.mpr ⟨k, hm⟩) hp f (hf' ▸ hsep)

/-- In a complete walk the bound is attained. Only the set of words at
the given placement matters. -/
theorem Encodes.read_iff (hc : Encodes z k) (hk : 2 ≤ k) (hm : m = 2 * k)
    {e : Order m} {v : Word m}
    (ht : ∀ w, Realizable z w ↔ ∃ i : Fin (2 * m), w = walk e v i.val) :
    Resolves z q ↔ m ≤ q := by
  refine ⟨hc.read_lower hk hm, fun hq ↦ ?_⟩
  obtain ⟨f, hf⟩ := after_first e v (by omega)
  apply Resolves.mono (q := m) _ hq (by omega)
  exact resolves_iff.mpr ⟨_, fun i ↦ (ht _).mpr ⟨f i, rfl⟩, hf⟩

theorem qutrit_no_five {z : Fin 6 × Site → ℂ} (hc : Encodes z 3) : ¬Resolves z 5 :=
  fun hr ↦ absurd (hc.read_lower (by decide) rfl hr) (by decide)

/-- An infinite orbit supplies a stable menu with simultaneous sharp costs.
The orders, radii and starting point need no further restrictions. -/
theorem orbit_joint {a b : ℕ} {r s : ℝ} {x : ℂ} (hi : (orbit a b r s x).Infinite)
    (hk : 2 ≤ k) (hm : m = 2 * k) :
    ∃ z : Fin m × Site → ℂ, (∀ p, z p ∈ orbit a b r s x) ∧
      MovableTable z PatternSynthesis.row ∧ Encodes z k ∧ ∀ q, Resolves z q ↔ m ≤ q := by
  obtain ⟨p, hp, ht⟩ := orbit_bank (m := m) hi (by omega)
  have hu := ht (FiniteSwitch.twice m) (fun _ ↦ false)
  have he : (fun i : Fin (2 * m) ↦ walk (FiniteSwitch.twice m) (fun _ ↦ false) i.val) =
      PatternSynthesis.row := funext FiniteSwitch.twice_walk
  rw [he] at hu
  obtain ⟨V, hc, hs, hr⟩ := (PatternCapacity.exists_iff (m := m) (k := k)
    (by omega) (by omega)).mpr (by omega)
  refine ⟨_, fun _ ↦ hp _, hu, ⟨V, hc, ?_, hr⟩, fun _ ↦ exact_iff hu.at_center.2 (by omega)⟩
  intro i w hi
  obtain ⟨j, rfl⟩ := hs i w hi
  exact (hu.at_center.2 _).mpr ⟨j, rfl⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
