/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.HorseshoeCoding
public import TDCSG.Basic
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

/-!
# Positive entropy for one fixed logistic disk word

Repeat each of the two generators twice its order, in consecutive blocks.
The sharp word is the identity. For a narrow logistic transition in squared
radius, the smoothed word has a compact forward-invariant subsystem factoring
onto the one-sided full shift on four symbols. We bound its topological entropy
directly by separated orbit segments.
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe

noncomputable section

variable {s h : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- For one positive scale and every length `m`, there are `4 ^ m` distinguishable
orbits in the survivor set. The dynamical balls of that scale are pairwise disjoint. -/
theorem separated (hs : |s| = 1) (hf : Spans f) :
    ∃ ε > 0, ∀ m : ℕ, ∃ A : Finset ℂ, A.card = 4 ^ m ∧
      IsDynNetIn (cycle s f) (survivor s f) {p | dist p.1 p.2 < ε} m A := by
  classical
  obtain ⟨δ, hδ, h⟩ := label_scale s hf.continuous
  refine ⟨δ / 2, by positivity, fun m ↦ ?_⟩
  have liftWord (w : Fin m → Letter) :
      ∃ z ∈ survivor s f, ∀ i : Fin m, code s f z i = w i := by
    let w' : ℕ → Letter := fun k ↦ if hk : k < m then w ⟨k, hk⟩ else (false, false)
    obtain ⟨z, hz, he⟩ := surjOn_code hs hf (mem_univ w')
    exact ⟨z, hz, fun i ↦ by rw [he]; simp [w']⟩
  choose point hmem hcode using liftWord
  have hinj : Function.Injective point := by
    intro w v he
    funext i
    rw [← hcode w i, he, hcode]
  refine ⟨Finset.univ.image point, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hinj, Letter]
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact hmem w
  · intro x hx y hy hne
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    apply disjoint_left.mpr
    intro z hz hz'
    rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage] at hz hz'
    apply hne
    congr 1
    funext i
    rw [← hcode w i, ← hcode v i]
    refine h _ ((mapsTo_survivor s f).iterate i (hmem w)) _
      ((mapsTo_survivor s f).iterate i (hmem v)) ?_
    have hw : dist ((cycle s f)^[i.val] (point w)) ((cycle s f)^[i.val] z) < δ / 2 :=
      hz i i.isLt
    have hv : dist ((cycle s f)^[i.val] (point v)) ((cycle s f)^[i.val] z) < δ / 2 :=
      hz' i i.isLt
    exact (dist_triangle_right _ _ _).trans_lt (by linarith)

/-- Entropy in natural units per full cycle, on a compact forward-invariant set. -/
theorem entropy (hs : |s| = 1) (hf : Spans f) :
    ENNReal.log 4 ≤ coverEntropy (cycle s f) (survivor s f) := by
  obtain ⟨ε, hε, h⟩ := separated hs hf
  refine le_trans ?_ (netEntropyEntourage_le_coverEntropy _ _ (Metric.dist_mem_uniformity hε))
  rw [← ExpGrowth.expGrowthSup_pow]
  apply ExpGrowth.expGrowthSup_monotone
  intro m
  obtain ⟨A, hc, hA⟩ := h m
  have hh := ENat.toENNReal_mono hA.card_le_netMaxcard
  simpa [hc] using hh

/-- Two positive blocks, in chronological order from left to right. -/
def twoBlocks (n : ℕ) (L R : ℂ → ℂ) := R^[2 * n] ∘ L^[2 * n]

/-- The sharp closed-disk word is the identity everywhere, including both rims. -/
theorem sharp_id (hn : n ≠ 0) :
    twoBlocks n (diskRotation n 0 1) (diskRotation n 1 1) = id := by
  simp [twoBlocks, two_mul, Function.iterate_add, iterate_diskRotation_self hn]

/-- The actual smoothed word with common sign, order, unit radius and width. -/
def word (s : ℝ) (n : ℕ) (h : ℝ) :=
  let g := logisticTurns (· ^ 2) s n 1 h
  twoBlocks n (twist 0 g) (twist 1 g)

/-- The unsigned turn across one full block of the word. -/
def turns (h r : ℝ) := 2 / (1 + Real.exp ((r ^ 2 - 1) / h))

theorem word_eq_cycle (hn : n ≠ 0) (s h : ℝ) : word s n h = cycle s (turns h) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hblock (c : ℂ) :
      (twist c (logisticTurns (· ^ 2) s n 1 h))^[2 * n] =
        twist c (fun r ↦ s * turns h r) := by
    funext z
    rw [iterate_twist, twist]
    congr 3
    simp only [logisticTurns, turns, one_pow, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  funext z
  simp only [word, twoBlocks, hblock, cycle, Function.comp_apply, step, twist, sub_zero,
    zero_add]
  rw [norm_sub_rev _ (1 : ℂ)]
  ring

theorem spans_turns (hh : 0 < h) (hsmall : h ≤ 1 / 100) : Spans (turns h) := by
  constructor
  · unfold turns
    exact continuous_const.div (by fun_prop) (fun _ ↦ by positivity)
  · have h₁ : 7 < Real.exp (-((a ^ 2 - 1) / h)) := by
      refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
      have : (a ^ 2 - 1) / h < -6 := (div_lt_iff₀ hh).mpr (by unfold a; linarith)
      linarith
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (by positivity)] at h₁
    rw [turns, le_div_iff₀ (by positivity)]
    linarith
  · have h₁ : 7 < Real.exp ((b ^ 2 - 1) / h) := by
      refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
      have : 6 < (b ^ 2 - 1) / h := (lt_div_iff₀ hh).mpr (by unfold b; linarith)
      linarith
    rw [turns, div_le_iff₀ (by positivity)]
    linarith

theorem continuous_word (hn : n ≠ 0) (s h : ℝ) : Continuous (word s n h) := by
  rw [word_eq_cycle hn]
  apply continuous_cycle
  unfold turns
  exact continuous_const.div (by fun_prop) (fun _ ↦ by positivity)

/-- The actual logistic word factors onto the four-shift and has entropy at least
`log 4` on its compact forward-invariant subsystem. -/
theorem logistic (hn : n ≠ 0) (hs : |s| = 1) (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    ∃ K ⊆ patch, IsCompact K ∧ MapsTo (word s n h) K K ∧
      ENNReal.log 4 ≤ coverEntropy (word s n h) K ∧
      ∃ π : ℂ → ℕ → Letter, ContinuousOn π K ∧ SurjOn π K univ ∧
        Function.Semiconj π (word s n h) (fun w k ↦ w (k + 1)) := by
  have hf := spans_turns hh hsmall
  rw [word_eq_cycle hn]
  exact ⟨survivor s (turns h), survivor_subset _ _, isCompact_survivor _ hf.continuous,
    mapsTo_survivor _ _, entropy hs hf, code s (turns h), continuousOn_code _ hf.continuous,
    surjOn_code hs hf, semiconj_code _ _⟩

end

end TDCSG.Smoothing.Horseshoe
