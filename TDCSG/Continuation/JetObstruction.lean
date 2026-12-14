/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.JetObstructionBasic
public import TDCSG.Continuation.BridgeLift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Finite loop certificates against polynomial differential equations

A lift of a scalar germ induces lifts of its derivatives. If finitely many
loops supply the block choices of `JetObstruction.eq_zero_of_blocks` in jets
at nearby points, there is no relation up to the stated degree and order.
Coefficients must return around the witnessing loops.
-/

@[expose] public section

open Filter Topology MvPolynomial

namespace TDCSG.Continuation

noncomputable section

variable {x y : ℂ} {γ : Path x y} {f g : ℂ → ℂ}

namespace Element

private def differentiated (e : Element) : Element :=
  of e.exists_rep.choose_spec.choose.deriv

private theorem differentiated_of (hf : AnalyticAt ℂ f x) :
    differentiated (of hf) = of hf.deriv := by
  apply of_eq_iff.mpr
  exact (of_eq_iff.mp (of hf).exists_rep.choose_spec.choose_spec).symm.deriv

private theorem continuous_differentiated : Continuous differentiated := by
  rw [continuous_def]
  intro U hu f x hf h
  change differentiated (of hf) ∈ U at h
  rw [differentiated_of] at h
  filter_upwards [hu _ _ hf.deriv h] with z hz hz'
  change differentiated (of hz') ∈ U
  rw [differentiated_of]
  exact hz _

end Element

namespace AnalyticPath

open Element

/-- Differentiation commutes with analytic continuation along any given path. -/
theorem Lift.deriv (h : Lift γ f g) : Lift γ (deriv f) (deriv g) := by
  obtain ⟨u, v, hu, hv, he, he', s, hs⟩ := h
  refine ⟨_, _, hu.deriv, hv.deriv, Germ.coe_eq.mpr (Germ.coe_eq.mp he).deriv,
    Germ.coe_eq.mpr (Germ.coe_eq.mp he').deriv, ?_, ?_⟩
  · exact (s.map continuous_differentiated).cast
      (differentiated_of hu).symm (differentiated_of hv).symm
  · exact hs

/-- The same path works at every order of differentiation. -/
theorem Lift.iteratedDeriv (h : Lift γ f g) (k : ℕ) :
    Lift γ (iteratedDeriv k f) (iteratedDeriv k g) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.deriv

end AnalyticPath

namespace JetObstruction

open AnalyticPath

/-- The first `n` derivatives starting with order zero, without factorials. -/
def jet (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : Fin n → ℂ := fun i ↦ iteratedDeriv i.val f z

variable {R : Type*} [CommSemiring R] {d m n : ℕ}

/-- Transport a polynomial differential expression with returning coefficients. -/
theorem lift_eval {γ : Path x x} (h : Lift γ f g) (c : ℂ → R →+* ℂ)
    (hc : ∀ a, Lift γ (fun z ↦ c z a) (fun z ↦ c z a)) (p : MvPolynomial (Fin n) R) :
    Lift γ (fun z ↦ eval (jet n f z) (MvPolynomial.map (c z) p))
      (fun z ↦ eval (jet n g z) (MvPolynomial.map (c z) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [map_C, eval_C] using hc a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, map_X, eval_X]
    exact hp.mul (h.iteratedDeriv i.val)

/-- If the coefficient ring embeds into germs on a punctured neighbourhood and its
elements return on the indicated loops, the jet choices rule out relations.
Only the jets of the terminal germs are prescribed, and only near the base point. -/
theorem eq_zero_of_lifts (p : MvPolynomial (Fin n) R) (c : ℂ → R →+* ℂ)
    (D : Fin d → Fin m → ℂ → Fin n → ℂ) (hd : p.totalDegree ≤ d)
    (hc : ∀ a, (∀ᶠ z in 𝓝[≠] x, c z a = 0) → a = 0)
    (hs : ∀ᶠ z in 𝓝[≠] x, ∀ i, Submodule.span ℂ (Set.range fun j ↦ D i j z) = ⊤)
    (hl : ∀ u : Fin d → Option (Fin m), ∃ (γ : Path x x) (g : ℂ → ℂ), Lift γ f g ∧
      (∀ a, Lift γ (fun z ↦ c z a) (fun z ↦ c z a)) ∧
      ∀ᶠ z in 𝓝 x, jet n g z = jet n f z + ∑ i, (u i).elim 0 (fun j ↦ D i j z))
    (he : ∀ᶠ z in 𝓝 x, eval (jet n f z) (MvPolynomial.map (c z) p) = 0) : p = 0 := by
  have hv : ∀ᶠ z in 𝓝 x, ∀ u : Fin d → Option (Fin m),
      eval (jet n f z + ∑ i, (u i).elim 0 (fun j ↦ D i j z)) (MvPolynomial.map (c z) p) = 0 := by
    apply eventually_all.mpr
    intro u
    obtain ⟨γ, g, hg, ha, hj⟩ := hl u
    have h := lift_eval hg c ha p
    rw [Germ.coe_eq.mpr (show _ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) from he)] at h
    have hz := Germ.coe_eq.mp (h.unique (entire γ (f := fun _ ↦ 0) fun _ ↦ analyticAt_const))
    filter_upwards [hj, hz] with z hjz hzz
    rw [← hjz]
    exact hzz
  have hz : ∀ᶠ z in 𝓝[≠] x, MvPolynomial.map (c z) p = 0 := by
    filter_upwards [hs, hv.filter_mono nhdsWithin_le_nhds] with z hsz hvz
    have hm : (MvPolynomial.map (c z) p).totalDegree ≤ d :=
      (Finset.sup_mono (support_map_subset (c z) p)).trans hd
    apply eq_zero_of_blocks _ (jet n f z) (fun i ↦ Set.range fun j ↦ D i j z) hm hsz
    intro v h
    have hopt (i) : ∃ u : Option (Fin m), u.elim 0 (fun j ↦ D i j z) = v i := by
      rcases h i with he | ⟨j, hj⟩
      · exact ⟨none, he.symm⟩
      · exact ⟨some j, hj⟩
    choose u hu using hopt
    simpa only [hu] using hvz u
  apply MvPolynomial.ext
  intro s
  change p.coeff s = 0
  apply hc
  filter_upwards [hz] with z hz'
  rw [← coeff_map, hz']
  rfl

/-- A finite loop test over the polynomial ring in the path coordinate.
For `n = r + 1`, the variables stand for `f, f', …, f⁽ʳ⁾`. -/
theorem eq_zero_of_polynomial_lifts (p : MvPolynomial (Fin n) (Polynomial ℂ))
    (D : Fin d → Fin m → ℂ → Fin n → ℂ) (hd : p.totalDegree ≤ d)
    (hs : ∀ᶠ z in 𝓝[≠] x, ∀ i, Submodule.span ℂ (Set.range fun j ↦ D i j z) = ⊤)
    (hl : ∀ u : Fin d → Option (Fin m), ∃ (γ : Path x x) (g : ℂ → ℂ), Lift γ f g ∧
      ∀ᶠ z in 𝓝 x, jet n g z = jet n f z + ∑ i, (u i).elim 0 (fun j ↦ D i j z))
    (he : ∀ᶠ z in 𝓝 x, eval (jet n f z)
      (MvPolynomial.map (Polynomial.evalRingHom z) p) = 0) : p = 0 := by
  refine eq_zero_of_lifts (f := f) (x := x) p Polynomial.evalRingHom D hd ?_ hs ?_ he
  · intro a ha
    apply Polynomial.eq_of_infinite_eval_eq
    intro h
    obtain ⟨z, hz, hn⟩ := (ha.and (show ∀ᶠ z in 𝓝[≠] x, a.eval z ≠ Polynomial.eval z 0 from
      nhdsNE_le_cofinite x h.compl_mem_cofinite)).exists
    exact hn (hz.trans Polynomial.eval_zero.symm)
  · intro u
    obtain ⟨γ, g, hg, hj⟩ := hl u
    refine ⟨γ, g, hg, ?_, hj⟩
    intro a
    apply entire
    intro w
    induction a using Polynomial.induction_on with
    | C a => simpa using (analyticAt_const (𝕜 := ℂ) (v := a) (x := w))
    | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
    | monomial k a _ =>
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact analyticAt_const.mul (analyticAt_id.pow _)

/-- For analytic jumps it suffices to realize the sums of the functions themselves.
A separate loop can witness each choice. No group action on all germs is assumed. -/
theorem eq_zero_of_jumps (p : MvPolynomial (Fin n) (Polynomial ℂ))
    (D : Fin d → Fin m → ℂ → ℂ) (hd : p.totalDegree ≤ d) (hf : AnalyticAt ℂ f x)
    (ha : ∀ i j, AnalyticAt ℂ (D i j) x)
    (hs : ∀ᶠ z in 𝓝[≠] x, ∀ i, Submodule.span ℂ (Set.range fun j ↦ jet n (D i j) z) = ⊤)
    (hl : ∀ u : Fin d → Option (Fin m), ∃ γ : Path x x,
      Lift γ f (f + ∑ i, (u i).elim 0 (D i)))
    (he : ∀ᶠ z in 𝓝 x, eval (jet n f z)
      (MvPolynomial.map (Polynomial.evalRingHom z) p) = 0) : p = 0 := by
  refine eq_zero_of_polynomial_lifts p (fun i j ↦ jet n (D i j)) hd hs ?_ he
  intro u
  obtain ⟨γ, hg⟩ := hl u
  let F := fun i ↦ (u i).elim 0 (D i)
  have hF (i) : AnalyticAt ℂ (F i) x := by
    unfold F
    cases u i with
    | none => exact analyticAt_const
    | some j => exact ha i j
  refine ⟨γ, f + ∑ i, F i, ?_, ?_⟩
  · rw [Germ.coe_add]
    exact hg
  have hA : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (F i) z :=
    eventually_all.mpr fun i ↦ (hF i).eventually_analyticAt
  filter_upwards [hf.eventually_analyticAt, hA] with z hfz haz
  funext k
  have hsum := Finset.univ.analyticAt_sum (f := F) (fun i _ ↦ haz i)
  rw [Pi.add_apply, Finset.sum_apply]
  unfold jet
  rw [iteratedDeriv_add hfz.contDiffAt hsum.contDiffAt,
    iteratedDeriv_sum (f := F) (fun i _ ↦ (haz i).contDiffAt)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  cases u i with
  | some j => rfl
  | none => exact iteratedDeriv_const_zero

end JetObstruction

end

end TDCSG.Continuation
