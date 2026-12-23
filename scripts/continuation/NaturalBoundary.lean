/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.NaturalBoundary

/-!
# Downstream examples for the dyadic natural boundary

Run `lake env lean scripts/continuation/NaturalBoundary.lean`.
-/

open Filter Set Topology TDCSG.Continuation TDCSG.Continuation.AnalyticPath
  TDCSG.Continuation.NaturalBoundary

noncomputable section

example (a : ℝ) (z : ℂ) (hz : z.re ≤ a) :
    HasSum (fun n : ℕ ↦ Complex.exp
      ((z - a) * ↑((2 : ℝ) ^ (n + 1)) - ↑(Real.sqrt (2 ^ (n + 1))))) (series a z) := by
  have h : HasSum (fun n ↦ term a 0 n z) (series a z) := (summable_term hz 0 0).hasSum
  simpa only [term, freq, pow_zero, one_mul] using h

example : HasSum (mass 0) 1 := hasSum_mass le_rfl

example : moment 0 0 = 1 := by
  simpa [moment] using (Complex.hasSum_ofReal.mpr (hasSum_mass (a := 0) le_rfl)).tsum_eq

example (j : ℕ) : ContinuousWithinAt (jet 0 0 j) {z | z.re ≤ 0} 0 :=
  continuousOn_jet 0 0 j _ (by simp)

example (f : ℂ → ℂ) (hf : MeromorphicAt f 0) :
    ¬ f =ᶠ[𝓝[{z | z.re < 0}] 0] (fun z ↦ z * series 0 z + 1) := by
  exact no_meromorphic_mul_add (P := id) (R := fun _ ↦ 1) (by simp)
    analyticAt_id.meromorphicAt (fun h ↦
      (h.and self_mem_nhdsWithin).exists.elim fun _ hz ↦ hz.2 hz.1)
    analyticAt_const.meromorphicAt hf

private def touch : Path (-1 : ℂ) (-1) :=
  ⟨⟨fun t ↦ -((2 * (t : ℝ) - 1 : ℂ) ^ 2), by fun_prop⟩, by norm_num, by norm_num⟩

example : (moment 0 : Germ (𝓝 (-1 : ℂ)) ℂ) ∉ domain touch := by
  rw [(naturalLine_moment le_rfl).mem_domain_iff (by norm_num)]
  intro h
  have := h ⟨1 / 2, by norm_num, by norm_num⟩
  norm_num [touch] at this

example {D : ResidueChart} (hD : UniversalWordChart D) :
    WordTransport D (Path.refl (-1 : ℂ)) (series 0) (series 0) := by
  rw [(naturalLine_series 0).wordTransport_iff hD (by norm_num)]
  norm_num

example : ∃ G, NaturalLine 0 G ∧
    ∀ z ∈ ({-1, -2} : Finset ℂ), ∀ j ≤ 17, iteratedDeriv j G z = iteratedDeriv j Complex.exp z := by
  apply exists_matching 0 _ (fun _ ↦ 17)
  · simp
  · exact fun _ ↦ analyticAt_id.cexp

example {F R : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F {z | z.re < 0})
    (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (he : ∀ z : ℂ, -1 < z.re → z.re < 0 → F z = factor 1 z * moment 0 z + R z) :
    (F : Germ (𝓝 (-1 : ℂ)) ℂ) ∉ domain touch := by
  rw [(naturalLine_of_endpoint le_rfl zero_lt_one hF hR he).mem_domain_iff (by norm_num)]
  intro h
  have := h ⟨1 / 2, by norm_num, by norm_num⟩
  norm_num [touch] at this

#print axioms analyticOnNhd_series
#print axioms continuous_extension
#print axioms norm_jet_le
#print axioms uniform_jet
#print axioms continuous_extension_moment
#print axioms no_extension_of_phase
#print axioms no_meromorphic
#print axioms no_meromorphic_mul_add
#print axioms naturalLine_series
#print axioms naturalLine_mul_add
#print axioms exists_matching
#print axioms NaturalLine.mem_domain_iff
#print axioms NaturalLine.wordTransport_iff
#print axioms cut_mem
#print axioms mass_pos
#print axioms hasSum_mass
#print axioms hasSum_moment
#print axioms naturalLine_moment
#print axioms factor_regular
#print axioms naturalLine_of_endpoint
