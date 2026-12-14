/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.WordAtlas
import TDCSG.Continuation.ResidueExamples
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Telescope the disk coordinates around a change of branch
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

variable {x y : ℂ} {D : ResidueChart} {γ : Path x x} {f g : ℂ → ℂ}

/-- A chain of simultaneous patches between different germs at the same base point.
The chain uses the overlap graph and need not be chronological. The last-to-first
transition is legal there but fails the residue test. Including it makes the
composite physical permutation the identity on the entire plane. -/
def WordBranchChange (D : ResidueChart) (γ : Path x x) (f g : ℂ → ℂ) : Prop :=
  ∃ (N : ℕ) (δ : ℝ) (S : Finset (WordPatch D)) (p q : S) (ps : List S),
    WordAtlasOn D γ f g N δ S ∧
    0 ∈ p.val.times ∧ 1 ∈ q.val.times ∧
    (p :: ps).IsChain (fun u v ↦ (u.val.times ∩ v.val.times).Nonempty) ∧
    (p :: ps).getLast (by simp) = q ∧
    x ∈ q.val.disk N δ ∩ p.val.disk N δ ∧
    q.val.read N δ x = g x ∧ p.val.read N δ x = f x ∧
    ¬ q.val.agrees p.val N δ ∧
    (∀ z, applyWord 10 2 (p.val.move.chain
      (ps.map (fun u ↦ u.val.move) ++ [p.val.move])) z = z)

/-- A changed germ forces failure of agreement on the closing lens, even when
its scalar value at the base point is unchanged. -/
theorem WordTransport.branchChange (h : WordTransport D γ f g)
    (hne : (f : Germ (𝓝 x) ℂ) ≠ g) :
    WordBranchChange D γ f g := by
  obtain ⟨N, δ, S, ha⟩ := h
  obtain ⟨-, -, -, hd, hcov, hpatch, -, h₀, h₁⟩ := id ha
  obtain ⟨p, hp, ht⟩ := hcov 0
  obtain ⟨q, hq, ht'⟩ := hcov 1
  have he : (⋃ i : S, i.val.times) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨u, hu, htu⟩ := hcov t
    exact mem_iUnion.mpr ⟨⟨u, hu⟩, htu⟩
  have hc : IsPreconnected (⋃ i : S, i.val.times) := he.symm ▸ isPreconnected_univ
  have hr := hc.transGen_of_iUnion (fun i ↦ (hpatch _ i.property).1)
    ⟨p, hp⟩ ⟨q, hq⟩ ⟨0, ht⟩ ⟨1, ht'⟩
  obtain ⟨ps, hps, he'⟩ := List.exists_isChain_cons_of_relationReflTransGen hr.to_reflTransGen
  have hx : x ∈ q.disk N δ ∩ p.disk N δ :=
    ⟨γ.target ▸ (hpatch _ hq).2 ht', γ.source ▸ (hpatch _ hp).2 ht⟩
  have hf : p.read N δ x = f x := (Germ.coe_eq.mp (h₀ p hp ht)).eq_of_nhds
  have hg : q.read N δ x = g x := (Germ.coe_eq.mp (h₁ q hq ht')).eq_of_nhds
  refine ⟨N, δ, S, ⟨p, hp⟩, ⟨q, hq⟩, ps, ha, ht, ht', hps, he', hx, hg, hf,
    fun hag ↦ ?_, p.move.apply_cycle _⟩
  have heq := ((WordPatch.agrees_iff hd).mp hag).eventuallyEq_of_mem
    (((q.isOpen_disk N δ).inter (p.isOpen_disk N δ)).mem_nhds hx)
  exact hne ((h₀ p hp ht).symm.trans ((Germ.coe_eq.mpr heq.symm).trans (h₁ q hq ht')))

theorem WordTransport.branchChange_of_ne (h : WordTransport D γ f g) (hne : f x ≠ g x) :
    WordBranchChange D γ f g :=
  h.branchChange fun he ↦ hne (Germ.coe_eq.mp he).eq_of_nhds

/-- A loop avoiding zero changes the square-root branch while the actual disk
permutations telescope. No atlas can instead continue to the initial branch. -/
theorem squareRoot_wordTransport (hD : UniversalWordChart D) :
    ∃ (γ : Path (1 : ℂ) 1) (f : ℂ → ℂ), (∀ t, γ t ≠ 0) ∧ AnalyticAt ℂ f 1 ∧
      f 1 = 1 ∧ (∀ᶠ z in 𝓝 (1 : ℂ), f z ^ 2 = z) ∧ WordTransport D γ f (-f) ∧
      WordBranchChange D γ f (-f) ∧ ¬ WordTransport D γ f f := by
  obtain ⟨γ, f, hγ, hf, hv, hs, hj, hn⟩ := squareRoot_jetTransport
  have ht := (lift_iff_wordTransport hD).mp ((lift_iff_jetTransport hf hf.neg).mpr hj)
  exact ⟨γ, f, hγ, hf, hv, hs, ht, ht.branchChange_of_ne (by norm_num [hv]),
    fun h ↦ hn ((lift_iff_wordTransport hD).mpr h).residueTransport⟩

/-- Multiplication by the vanishing factor gives two visits with the same value.
The derivatives differ, so agreement still fails on the closing lens. -/
theorem squareRoot_wordTransport_collision (hD : UniversalWordChart D) :
    ∃ (γ : Path (1 : ℂ) 1) (f g : ℂ → ℂ), f 1 = g 1 ∧ WordBranchChange D γ f g := by
  obtain ⟨γ, f, -, hf, hv, -, ht, -, -⟩ := squareRoot_wordTransport hD
  let z₁ := fun z : ℂ ↦ z - 1
  have hz (x : ℂ) : AnalyticAt ℂ z₁ x := analyticAt_id.sub analyticAt_const
  have h := (entire γ hz).mul ((lift_iff_wordTransport hD).mpr ht)
  rw [← Germ.coe_mul, ← Germ.coe_neg, ← Germ.coe_mul] at h
  refine ⟨γ, z₁ * f, z₁ * (-f), by simp [z₁], ((lift_iff_wordTransport hD).mp h).branchChange ?_⟩
  intro he
  have hEq := Germ.coe_eq.mp he
  have hdiff : HasDerivAt z₁ 1 1 := (hasDerivAt_id' (1 : ℂ)).sub_const 1
  have hplus := hdiff.mul hf.differentiableAt.hasDerivAt
  have hminus := hdiff.mul hf.neg.differentiableAt.hasDerivAt
  have hfalse := (hplus.congr_of_eventuallyEq hEq.symm).unique hminus
  norm_num [z₁, hv] at hfalse

/-- No terminal germ can pass the word test for a reciprocal through its pole. -/
theorem no_wordTransport_inv (hD : UniversalWordChart D) {γ : Path x y} (hx : x ≠ 0)
    (h : ∃ t, γ t = 0) (b : Germ (𝓝 y) ℂ) : ¬ WordTransport D γ (fun z : ℂ ↦ z⁻¹) b :=
  fun ht ↦ no_residueTransport_inv hx h b ((lift_iff_wordTransport hD).mpr ht).residueTransport

end

end TDCSG.Continuation.AnalyticPath
