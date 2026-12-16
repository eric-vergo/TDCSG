/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.StarCapacityLower
public import TDCSG.Tiling.StarCapacityUpper

/-! # Exact logical dimension of the star table -/

@[expose] public noncomputable section

open TDCSG.Physics.Code TDCSG.Tiling.Distance

namespace TDCSG.Tiling.StarCapacity

open StarTable

variable {d k : ℕ}

theorem Achievable.dim_le (h : Achievable d k) : k ≤ 2 := by
  by_cases hk : k = 0
  · omega
  have : NeZero k := ⟨hk⟩
  obtain ⟨V, hc, hs, hr⟩ := h
  exact hs.dim_le hc fun x ↦ (hr x).detects

/-- A one-dimensional code needs no surviving sites. -/
theorem trivial_code (d : ℕ) : Achievable d 1 := by
  let w := state (d := d) 0 false
  let V := fun _ : Fin 1 ↦ ket w
  have hc : IsCode V := by
    intro i j
    simp only [V, overlap_ket, Subsingleton.elim i j, ite_true]
  refine ⟨V, hc, ?_, fun x ↦ hc.recoverable_iff.mpr ?_⟩
  · intro i y hy
    by_cases he : y = w
    · exact ⟨0, false, he.symm⟩
    · exact (hy (ite_eq_right he)).elim
  apply detects_iff.mpr
  intro e f
  exact ⟨unitGram V {x} e f 0 0, fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp⟩

/-- A qubit is possible exactly when the table has at least seven sites. -/
theorem qubit_iff : Achievable d 2 ↔ 6 ≤ d := by
  constructor
  · rintro ⟨V, hc, hs, hr⟩
    exact hs.six_le hc fun x ↦ (hr x).detects
  · intro hd
    exact ⟨column hd, column_isCode hd, column_supported hd, column_recoverable hd⟩

/-- Every positive logical code dimension correcting a known singleton erasure. -/
theorem exists_iff (hk : 0 < k) : Achievable d k ↔ k = 1 ∨ k = 2 ∧ 6 ≤ d := by
  constructor
  · intro h
    have hle := h.dim_le
    by_cases hk' : k = 1
    · exact .inl hk'
    have he : k = 2 := by omega
    subst k
    exact .inr ⟨rfl, qubit_iff.mp h⟩
  · rintro (rfl | ⟨rfl, hd⟩)
    · exact trivial_code d
    · exact qubit_iff.mpr hd

/-- Maximum dimension over all encoders on the full physical register supported
in the star table. -/
theorem capacity (d : ℕ) :
    IsGreatest {k : ℕ | 0 < k ∧ Achievable d k} (if 6 ≤ d then 2 else 1) := by
  by_cases hd : 6 ≤ d
  · rw [ite_eq_left hd]
    exact ⟨⟨by decide, qubit_iff.mpr hd⟩, fun _ h ↦ h.2.dim_le⟩
  · rw [ite_eq_right hd]
    refine ⟨⟨by decide, trivial_code d⟩, fun k hk ↦ ?_⟩
    have h := (exists_iff hk.1).mp hk.2
    omega

end TDCSG.Tiling.StarCapacity
