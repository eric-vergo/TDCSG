/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpectralRoofMarker
public import TDCSG.Physics.PrimeEntropy
public import TDCSG.Smoothing.Horseshoe
public import TDCSG.Suspension.ClockPath

/-!
# Prime times on the logistic factor and the golden suspensions

The logistic statement uses periodic points of the actual word. It requires no
lifting of symbolic cycles. The two suspension clocks are tested on arbitrary
finite segments. Prime quotient entropies supply a comparison family of times.
-/

@[expose] public section

noncomputable section

open Real TDCSG.Smoothing TDCSG.Smoothing.Horseshoe TDCSG.Suspension TDCSG.Five.PrimeModes
  TDCSG.PermutationWires

namespace TDCSG.Physics.Spectral

variable {ι : Type*} [Fintype ι] {p : ι → ℕ}

/-- Each closed orbit of the actual smoothed word gives a periodic code. The converse
is unnecessary. The potential may depend on the full disk position. -/
theorem prime_card_le_logistic (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {m : ℕ} (hm : m ≠ 0) (s h : ℝ) (d : ℕ) (t : (Fin (d + 1) → Horseshoe.Letter) → ℝ)
    (c : ℝ) (u : ℂ → ℝ)
    (ht : ∀ i, ∃ (k : ℤ) (n : ℕ) (z : ℂ), k ≠ 0 ∧ (word s m h)^[n] z = z ∧
      k * log (p i) = ∑ j ∈ Finset.range n,
        (c * t (fun a ↦ Horseshoe.code s (turns h) z (j + a.val)) +
          (u ((word s m h)^[j + 1] z) - u ((word s m h)^[j] z)))) :
    Fintype.card ι + 4 ^ d ≤ 4 ^ (d + 1) + 1 := by
  rw [word_eq_cycle hm] at ht
  have he : Fintype.card Horseshoe.Letter = 4 := by decide
  rw [← he]
  apply prime_card_le_blocks hp hi d t c
  intro i
  obtain ⟨k, n, z, hk, hz, htime⟩ := ht i
  refine ⟨k, n, Horseshoe.code s (turns h) z, fun j ↦ u ((cycle s (turns h))^[j] z), hk, ?_,
    by simpa only [Function.iterate_zero_apply] using congrArg u hz, htime⟩
  intro j
  rw [Horseshoe.code, Function.iterate_add_apply, hz]
  rfl

/-- The common unit can be arbitrary. Both unit return clocks and the two actual
letter clocks still share a single rational line, including exact wrap hits. -/
theorem prime_card_le_golden (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (c : ℝ)
    (h : ∀ i, ∃ (k : ℤ) (n : ℕ) (x : ℝ), k ≠ 0 ∧ x ∈ Set.Ico 0 1 ∧
      (k * log (p i) = c * n ∨ k * log (p i) = c * clock 5 1 alpha x n ∨
        k * log (p i) = c * clock 4 2 beta x n)) :
    Fintype.card ι ≤ 1 := by
  rw [← Fintype.card_unit]
  apply prime_card_le_menu hp hi (fun _ : Unit ↦ c)
  intro i
  obtain ⟨k, n, x, hk, hx, ht⟩ := h i
  refine ⟨k, hk, ?_⟩
  have hm (l : ℕ) : c * l ∈ Submodule.span ℚ (Set.range (fun _ : Unit ↦ c)) := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  rw [← fiveChord_path_length hx, ← tenChord_path_length hx] at ht
  rcases ht with ht | ht | ht <;> rw [ht] <;> apply hm

/-- The Bell entropies are measured in natural units. Different readings at the
same prime are counted only once. -/
theorem prime_card_le_bell [∀ i, Fact (p i).Prime] (hi : Function.Injective p)
    {E : Type*} [Fintype E] (t : E → ℝ) (f : ∀ i, Reading (p i))
    (h : ∀ i, ∃ k : ℤ, k ≠ 0 ∧ (k : ℝ) * (renyiTwo (bell (f i)) * log 2) ∈
      Submodule.span ℚ (Set.range t)) :
    Fintype.card ι ≤ Fintype.card E := by
  simp only [entropy_bell] at h
  exact prime_card_le_menu (fun _ ↦ Fact.out) hi t h

namespace Marker

open Filter Topology

/-- Two of the four labels serve as markers. Only one is needed for the encoded words. -/
def decode (a : Horseshoe.Letter) : Option Bool := if a.1 then some a.2 else none

theorem continuous_tick_decode :
    Continuous (fun w : ℕ → Horseshoe.Letter ↦ tick (decode ∘ w)) := by
  rw [continuous_iff_continuousAt]
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨k, hk, hsmall⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hε))).exists
  have he : ∀ᶠ v in 𝓝 w, ∀ j ∈ Set.Iic k, v j = w j := by
    apply (eventually_all_finite (Set.finite_Iic k)).mpr
    intro j _
    have hm : {w j} ∈ 𝓝 (w j) := (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
    have hc : ContinuousAt (fun v : ℕ → Horseshoe.Letter ↦ v j) w :=
      (continuous_apply j).continuousAt
    exact hc hm
  filter_upwards [he] with v hv
  rw [Real.dist_eq]
  exact (tick_variation hk (fun i hi ↦ congrArg decode (hv i hi))).trans_lt hsmall

/-- A continuous readout on the actual logistic survivor gives a periodic sequence
of times summing to `log n` per displayed period. The seed need not be periodic. -/
theorem logistic_readout {m : ℕ} (hm : m ≠ 0) {s h : ℝ} (hs : |s| = 1)
    (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    ∃ t : ℂ → ℝ, ContinuousOn t (survivor s (turns h)) ∧ (∀ z, log 2 / 2 ≤ t z) ∧
      ∀ n : ℕ, 2 ≤ n → ∃ (z : ℂ) (r : ℕ), z ∈ survivor s (turns h) ∧ 2 ≤ r ∧
        Function.Periodic (fun i ↦ t ((word s m h)^[i] z)) r ∧
        ∑ j ∈ Finset.range r, t ((word s m h)^[j] z) = log n := by
  have hf := spans_turns hh hsmall
  refine ⟨_, continuous_tick_decode.comp_continuousOn (continuousOn_code s hf.continuous),
    fun z ↦ tick_lower _, ?_⟩
  intro n hn
  obtain ⟨w, r, hr, hw, _, _, ht⟩ := realizes hn
  let enc : Option Bool → Horseshoe.Letter
    | none => (false, false)
    | some b => (true, b)
  have henc (a : Option Bool) : decode (enc a) = a := by cases a <;> rfl
  obtain ⟨z, hz, he⟩ := surjOn_code hs hf (Set.mem_univ (enc ∘ w))
  refine ⟨z, r, hz, hr, ?_⟩
  have hread (j : ℕ) : decode ∘ Horseshoe.code s (turns h) ((word s m h)^[j] z) =
      fun i ↦ w (j + i) := by
    funext i
    rw [Function.comp_apply, word_eq_cycle hm, Horseshoe.code, ← Function.iterate_add_apply,
      Nat.add_comm i j]
    change decode (Horseshoe.code s (turns h) z (j + i)) = _
    rw [he, Function.comp_apply, henc]
  simp only [Function.comp_apply, hread]
  refine ⟨?_, ht⟩
  intro j
  apply congrArg tick
  funext i
  rw [Nat.add_right_comm, hw]

end Marker

end TDCSG.Physics.Spectral
