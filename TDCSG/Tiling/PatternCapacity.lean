/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternCapacityLower
public import TDCSG.Tiling.PatternCapacityUpper
public import TDCSG.Tiling.PatternSynthesisStride

/-! # Maximum logical dimension for one-site loss on the common table -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.PatternCapacity

variable {m k : ℕ}

/-- All positive logical dimensions on the given support with exact recovery
of every known singleton loss. -/
theorem exists_iff (hm : 2 ≤ m) (hk : 0 < k) :
    (∃ V : Fin k → (Fin m → Bool) → ℂ,
      IsCode V ∧ Supported V ∧ ∀ t, Recoverable V {t}) ↔ k ≤ m / 2 := by
  constructor
  · rintro ⟨V, hc, hs, hr⟩
    simpa using hs.card_le hm hc hr
  intro h
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (m / 2) := ⟨by omega⟩
  let f := Fin.castLE h
  have hf : Function.Injective f :=
    fun i j he ↦ Fin.ext (congrArg (Fin.val (n := m / 2)) he)
  have hc : IsCode (column m ∘ f) := by
    intro i j
    simpa only [hf.eq_iff] using! isCode m (f i) (f j)
  refine ⟨_, hc, fun i ↦ supported m (f i), fun t ↦ hc.recoverable_iff.mpr ?_⟩
  apply detects_iff.mpr
  intro e g
  obtain ⟨c, he⟩ := detects_iff.mp (recoverable hm t).detects e g
  exact ⟨c, fun i j ↦ by simpa only [hf.eq_iff] using! he (f i) (f j)⟩

/-- The optimum ranges over arbitrary complex amplitudes on the full physical register.
Different singleton losses can use different decoding isometries. -/
theorem capacity (hm : 2 ≤ m) :
    IsGreatest {k : ℕ | 0 < k ∧ ∃ V : Fin k → (Fin m → Bool) → ℂ,
      IsCode V ∧ Supported V ∧ ∀ t, Recoverable V {t}} (m / 2) :=
  ⟨⟨by omega, column m, isCode m, supported m, recoverable hm⟩,
    fun _ hk ↦ (exists_iff hm hk.1).mp hk.2⟩

/-- At any positive length a one-dimensional message needs no surviving sites. -/
theorem trivial_code (hm : 0 < m) :
    ∃ V : Fin 1 → (Fin m → Bool) → ℂ,
      IsCode V ∧ Supported V ∧ ∀ s, Recoverable V s := by
  let w := row (m := m) ⟨0, by omega⟩
  let V := fun _ : Fin 1 ↦ ket w
  have hc : IsCode V := by
    intro i j
    simp only [V, overlap_ket, Subsingleton.elim i j, ite_true]
  refine ⟨V, hc, ?_, fun s ↦ hc.recoverable_iff.mpr ?_⟩
  · intro i y hy
    by_cases h : y = w
    · exact ⟨_, h.symm⟩
    exact (hy (ite_eq_right h)).elim
  apply detects_iff.mpr
  intro e f
  exact ⟨unitGram V s e f 0 0, fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp⟩

/-- On this table any nontrivial code correcting all singleton losses has distance
exactly two. The periodic realization supplies the distance upper bound. -/
theorem Supported.distance_eq {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L]
    {V : L → (Fin m → Bool) → ℂ} (h : Supported V) (hm : 0 < m) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) : distance V = 2 := by
  apply le_antisymm
  · classical
    apply FactorLeak.sample_distance_le_two hc (slope m) (fun t ↦ t.val * 2)
    intro i w hw
    obtain ⟨r, rfl⟩ := h i w hw
    have hrow : row r ∈ language (slope m) (fun t : Fin m ↦ t.val * 2) := by
      rw [(periodic_table hm).exhaust hm]
      exact Finset.mem_image_of_mem row (Finset.mem_univ r)
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hrow).2
    exact ⟨x, fun j ↦ (hx j).symm⟩
  · obtain ⟨s, hs, hn⟩ := hc.exists_bad
    have hp := hc.distance_pos
    by_contra! hlt
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    exact hn (hr t).detects

theorem distance_eq (hm : 4 ≤ m) : distance (column m) = 2 := by
  have : Nontrivial (Fin (m / 2)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_fin]
    omega
  exact (supported m).distance_eq (by omega) (isCode m) (recoverable (by omega))

end TDCSG.Tiling.PatternCapacity
