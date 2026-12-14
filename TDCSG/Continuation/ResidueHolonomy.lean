/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ResidueJets
public import TDCSG.Continuation.FiniteHolonomy
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite jet separation on a return orbit

The required depth can depend on the orbit. The obstruction to a universal
depth already exists at each point of every residue chart.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

variable {x : ℂ}

/-- No fixed jet depth distinguishes all represented germs, even in one chart. -/
theorem ResidueChart.indistinguishable (D : ResidueChart) (hc : x ∈ D.disk) (n : ℕ) :
    ∃ a b : D.A, D.HasJet a x n 0 ∧ D.HasJet b x n 0 ∧
      (D.value a : Germ (𝓝 x) ℂ) ≠ D.value b := by
  let a := (D.Z - algebraMap ℂ D.A x) ^ n
  refine ⟨a, 0, by simp [HasJet, a], by simp [HasJet], ?_⟩
  intro he
  have hz : D.value a =ᶠ[𝓝 x] (0 : ℂ → ℂ) := by
    apply (Germ.coe_eq.mp he).trans
    filter_upwards [(show IsOpen D.disk from isOpen_ball).eventually_mem hc] with z hz
    exact map_zero (D.character hz)
  have hm : D.value a =ᶠ[𝓝 x] (· - x) ^ n := by
    filter_upwards [(show IsOpen D.disk from isOpen_ball).eventually_mem hc] with z hz
    change D.character hz a = (z - x) ^ n
    unfold a
    rw [map_pow, map_sub, character_Z, AlgHom.commutes]
    rfl
  have ho := analyticOrderAt_congr (hm.symm.trans hz)
  simp [analyticOrderAt_centeredMonomial] at ho

namespace LoopFamily

variable (Γ : LoopFamily x) (a : Γ.common)

theorem mem_orbit_iff_residueTransport (b : Γ.common) :
    b ∈ Γ.orbit a ↔ ∃ γ ∈ Γ.loops, ResidueTransport γ a.val b.val := by
  simp only [Γ.mem_orbit, lift_iff_residueTransport]

/-- For an integral germ over the fixed algebra, some finite depth separates
every pair of returning germs in arbitrary charts representing them. -/
theorem exists_separating_depth (ha : IsIntegral Γ.fixed a) :
    ∃ n : ℕ, ∀ b ∈ Γ.orbit a, ∀ d ∈ Γ.orbit a, ∀ p q : ResiduePatch,
      x ∈ p.disk → x ∈ q.disk →
      (p.value : Germ (𝓝 x) ℂ) = b.val → (q.value : Germ (𝓝 x) ℂ) = d.val →
      ∀ v, p.chart.HasJet p.a x n v → q.chart.HasJet q.a x n v → b = d := by
  have hfin := (Γ.finite_iff_isIntegral a).mpr ha
  choose f hf he using Γ.exists_rep
  have h : ∀ᶠ n : ℕ in atTop, ∀ b ∈ Γ.orbit a, ∀ d ∈ Γ.orbit a,
      (∀ i < n, ResidueChart.taylor (f b) x i = ResidueChart.taylor (f d) x i) → b = d := by
    refine hfin.eventually_all.mpr fun b _ ↦ hfin.eventually_all.mpr fun d _ ↦ ?_
    by_cases hbd : b = d
    · exact Eventually.of_forall fun _ _ ↦ hbd
    have hne : ¬ ∀ i, ResidueChart.taylor (f b) x i = ResidueChart.taylor (f d) x i := by
      intro h
      apply hbd
      apply Subtype.ext
      rw [← he, ← he]
      exact (ResidueChart.germ_eq_iff_taylor (hf b) (hf d)).mpr h
    obtain ⟨i, hi⟩ := not_forall.mp hne
    exact (eventually_gt_atTop i).mono fun _ hin h ↦ (hi (h i hin)).elim
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨n, fun b hb d hd p q hp hq ep eq v vp vq ↦ hn b hb d hd fun i hi ↦ ?_⟩
  have ht (r : ResiduePatch) (hr : x ∈ r.disk) (u : Γ.common)
      (eu : (r.value : Germ (𝓝 x) ℂ) = u.val) (vu : r.chart.HasJet r.a x n v) :
      ResidueChart.taylor (f u) x i = v i := by
    have he' := Germ.coe_eq.mp ((he u).trans eu.symm)
    exact (congrArg (· / (i.factorial : ℂ)) (he'.iteratedDeriv_eq i)).trans
      ((r.chart.hasJet_iff _ hr _ _).mp vu i hi)
  exact (ht p hp b ep vp).trans (ht q hq d eq vq).symm

end LoopFamily

end

end TDCSG.Continuation.AnalyticPath
