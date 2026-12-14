/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Residue
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Gluing algebraic charts by jets at a single point

Divisibility by the n-th power of the coordinate difference reads the first
n Taylor coefficients. Even the overlap test can be confined to one point
if all powers are used.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

namespace ResidueChart

variable (D : ResidueChart)

/-- A jet is specified by complex coefficients, starting with the constant term. -/
def HasJet (a : D.A) (c : ℂ) (n : ℕ) (v : ℕ → ℂ) : Prop :=
  (D.Z - algebraMap ℂ D.A c) ^ n ∣
    a - ∑ i ∈ Finset.range n, (D.Z - algebraMap ℂ D.A c) ^ i * algebraMap ℂ D.A (v i)

/-- Taylor coefficients in the local variable at c. -/
def taylor (f : ℂ → ℂ) (c : ℂ) (i : ℕ) : ℂ :=
  iteratedDeriv i f c / i.factorial

end ResidueChart

/-- The two rings need not be the same. A single point in their common
disk suffices if they match to all orders there. -/
def ResiduePatch.Match (p q : ResiduePatch) : Prop :=
  ∃ c ∈ p.disk ∩ q.disk, ∀ n, ∃ v,
    p.chart.HasJet p.a c n v ∧ q.chart.HasJet q.a c n v

variable {x y : ℂ} {γ : Path x y}

/-- Transport with ring congruences on overlaps and prescribed jets at the ends. -/
def JetTransport (γ : Path x y) (f g : ℂ → ℂ) : Prop :=
  ∃ S : Finset ResiduePatch, ResidueCover γ S ∧
    (∀ p ∈ S, ∀ q ∈ S, (p.times ∩ q.times).Nonempty → p.Match q) ∧
    (∀ p ∈ S, 0 ∈ p.times → ∀ n, p.chart.HasJet p.a x n (ResidueChart.taylor f x)) ∧
    (∀ p ∈ S, 1 ∈ p.times → ∀ n, p.chart.HasJet p.a y n (ResidueChart.taylor g y))

namespace ResidueChart

variable (D : ResidueChart) {c : ℂ}

/-- A power of the coordinate difference divides an element precisely when
its scalar function has at least that order of vanishing. -/
theorem pow_dvd_iff (a : D.A) (hc : c ∈ D.disk) (n : ℕ) :
    (D.Z - algebraMap ℂ D.A c) ^ n ∣ a ↔ n ≤ analyticOrderAt (D.value a) c := by
  constructor
  · rintro ⟨q, rfl⟩
    apply (natCast_le_analyticOrderAt (D.analytic _ _ hc)).mpr
    refine ⟨D.value q, D.analytic q _ hc, ?_⟩
    filter_upwards [(show IsOpen D.disk from isOpen_ball).eventually_mem hc] with z hz
    change D.character hz _ = (z - c) ^ n * D.character hz q
    rw [map_mul, map_pow, map_sub, character_Z, AlgHom.commutes]
    rfl
  · induction n generalizing a with
    | zero => simp
    | succ n ih =>
      intro h
      have h0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        (D.analytic a _ hc)).mp h 0 (Nat.zero_lt_succ _)
      simp only [iteratedDeriv_zero] at h0
      obtain ⟨q, hq⟩ := D.dvd_sub a hc
      rw [h0, map_zero, sub_zero] at hq
      have he : D.value a =ᶠ[𝓝 c] fun z ↦ (z - c) * D.value q z := by
        filter_upwards [(show IsOpen D.disk from isOpen_ball).eventually_mem hc] with z hz
        change D.character hz a = (z - c) * D.character hz q
        rw [hq, map_mul, map_sub, character_Z, AlgHom.commutes]
        rfl
      rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul (by fun_prop) (D.analytic q _ hc),
        analyticOrderAt_id_sub_const_self, add_comm 1, Nat.cast_succ,
        ENat.add_le_add_iff_right ENat.one_ne_top] at h
      rw [hq, pow_succ']
      exact mul_dvd_mul_left _ (ih q h)

private theorem deriv_sum (c : ℂ) {n i : ℕ} (hi : i < n) (v : ℕ → ℂ) :
    iteratedDeriv i (fun z ↦ ∑ j ∈ Finset.range n, (z - c) ^ j • v j) c =
      i.factorial * v i := by
  let f (z : ℂ) := ∑ j ∈ Finset.range n, (z - c) ^ j • v j
  have h : iteratedDeriv i f c = iteratedDeriv i (fun z ↦ f (c + z)) 0 := by
    simp [iteratedDeriv_comp_const_add]
  rw [h]
  simp only [f, add_sub_cancel_left]
  simp (disch := fun_prop) only [iteratedDeriv_fun_sum, iteratedDeriv_smul_const,
    iteratedDeriv_fun_pow_zero]
  simp [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hi)]

/-- Every jet exists and has unique coefficients below the chosen power. -/
theorem hasJet_iff (a : D.A) (hc : c ∈ D.disk) (n : ℕ) (v : ℕ → ℂ) :
    D.HasJet a c n v ↔ ∀ i < n, taylor (D.value a) c i = v i := by
  let f (z : ℂ) := ∑ i ∈ Finset.range n, (z - c) ^ i • v i
  have hf : AnalyticAt ℂ f c :=
    Finset.analyticAt_fun_sum _ (fun i _ ↦ by fun_prop)
  let b := a - ∑ i ∈ Finset.range n, (D.Z - algebraMap ℂ D.A c) ^ i * algebraMap ℂ D.A (v i)
  have he : D.value b =ᶠ[𝓝 c] fun z ↦ D.value a z - f z := by
    filter_upwards [(show IsOpen D.disk from isOpen_ball).eventually_mem hc] with z hz
    change D.character hz b = D.character hz a - f z
    simp only [b, map_sub, map_sum, map_mul, map_pow, character_Z, AlgHom.commutes]
    rfl
  rw [HasJet, D.pow_dvd_iff b hc, analyticOrderAt_congr he,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((D.analytic a _ hc).fun_sub hf)]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [iteratedDeriv_fun_sub (D.analytic a _ hc).contDiffAt hf.contDiffAt,
    sub_eq_zero, taylor, div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero i),
    mul_comm (v i), deriv_sum c hi]

/-- Equality in every finite quotient detects exactly the analytic germ.
In particular the kernel need not be assumed trivial. -/
theorem all_pow_dvd_iff (a b : D.A) (hc : c ∈ D.disk) :
    (∀ n : ℕ, (D.Z - algebraMap ℂ D.A c) ^ n ∣ a - b) ↔ EqOn (D.value a) (D.value b) D.disk := by
  have he : D.value (a - b) =ᶠ[𝓝 c] D.value a - D.value b := by
    filter_upwards [(show IsOpen D.disk from isOpen_ball).eventually_mem hc] with z hz
    exact map_sub (D.character hz) a b
  simp only [D.pow_dvd_iff _ hc, analyticOrderAt_congr he, ← ENat.eq_top_iff_forall_ge,
    analyticOrderAt_eq_top, Pi.sub_apply, sub_eq_zero]
  exact ⟨fun h ↦ (D.analytic a).eqOn_of_preconnected_of_eventuallyEq (D.analytic b)
    (convex_ball _ _).isPreconnected hc h,
    fun h ↦ h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hc)⟩

theorem germ_eq_iff_taylor {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    (f : Germ (𝓝 c) ℂ) = g ↔ ∀ i, taylor f c i = taylor g c i := by
  rw [Germ.coe_eq]
  constructor
  · exact fun h i ↦ congrArg (· / (i.factorial : ℂ)) (h.iteratedDeriv_eq i)
  · intro h
    have ho : analyticOrderAt (fun z ↦ f z - g z) c = ⊤ := by
      refine ENat.eq_top_iff_forall_ge.mpr fun n ↦
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.fun_sub hg)).mpr fun i _ ↦ ?_
      rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_eq_zero]
      exact (div_left_inj₀ (by exact_mod_cast Nat.factorial_ne_zero i :
        (i.factorial : ℂ) ≠ 0)).mp (h i)
    exact (analyticOrderAt_eq_top.mp ho).mono fun _ he ↦ sub_eq_zero.mp he

theorem germ_eq_iff_jets (a : D.A) (hc : c ∈ D.disk) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f c) :
    (D.value a : Germ (𝓝 c) ℂ) = f ↔ ∀ n, D.HasJet a c n (taylor f c) := by
  rw [germ_eq_iff_taylor (D.analytic a _ hc) hf]
  simp only [D.hasJet_iff _ hc]
  exact ⟨fun h _ i _ ↦ h i, fun h i ↦ h (i + 1) i (Nat.lt_succ_self _)⟩

end ResidueChart

namespace ResiduePatch

variable {p q : ResiduePatch}

theorem Match.agree (h : p.Match q) : EqOn p.value q.value (p.disk ∩ q.disk) := by
  obtain ⟨c, hc, h⟩ := h
  have hg : (p.value : Germ (𝓝 c) ℂ) = q.value := by
    apply (p.chart.germ_eq_iff_jets _ hc.1 (q.analytic _ hc.2)).mpr
    intro n
    obtain ⟨v, hp, hq⟩ := h n
    apply (p.chart.hasJet_iff _ hc.1 _ _).mpr
    intro i hi
    exact ((p.chart.hasJet_iff _ hc.1 _ _).mp hp i hi).trans
      ((q.chart.hasJet_iff _ hc.2 _ _).mp hq i hi).symm
  exact (p.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (q.analytic.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    hc (Germ.coe_eq.mp hg)

theorem match_of_eqOn {c : ℂ} (hc : c ∈ p.disk ∩ q.disk)
    (h : EqOn p.value q.value (p.disk ∩ q.disk)) : p.Match q := by
  have he := h.eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds hc)
  refine ⟨c, hc, fun n ↦ ⟨ResidueChart.taylor q.value c, ?_, ?_⟩⟩
  · exact (p.chart.germ_eq_iff_jets _ hc.1 (q.analytic _ hc.2)).mp (Germ.coe_eq.mpr he) n
  · exact (q.chart.germ_eq_iff_jets _ hc.2 (q.analytic _ hc.2)).mp rfl n

end ResiduePatch

/-- One comparison point per required overlap and Taylor data at the two ends
suffice for analytic input and output germs. -/
theorem lift_iff_jetTransport {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) :
    Lift γ f g ↔ JetTransport γ f g := by
  rw [lift_iff_residueTransport]
  have ends {S : Finset ResiduePatch} (hc : ResidueCover γ S)
      (p : ResiduePatch) (hp : p ∈ S) {t : unitInterval} (ht : t ∈ p.times)
      {z : ℂ} (hz : γ t = z) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u z) :=
    p.chart.germ_eq_iff_jets p.a (show z ∈ p.disk from hz ▸ (hc.2 p hp).2 ht) hu
  constructor
  · rintro ⟨S, hc, hm, h₀, h₁⟩
    refine ⟨S, hc, ?_, fun p hp ht ↦ (ends hc p hp ht γ.source hf).mp (h₀ p hp ht),
      fun p hp ht ↦ (ends hc p hp ht γ.target hg).mp (h₁ p hp ht)⟩
    intro p hp q hq ht
    obtain ⟨t, hp', hq'⟩ := ht
    exact ResiduePatch.match_of_eqOn ⟨(hc.2 p hp).2 hp', (hc.2 q hq).2 hq'⟩
      (hm p hp q hq ⟨t, hp', hq'⟩)
  · rintro ⟨S, hc, hm, h₀, h₁⟩
    exact ⟨S, hc, fun p hp q hq ht ↦ (hm p hp q hq ht).agree,
      fun p hp ht ↦ (ends hc p hp ht γ.source hf).mpr (h₀ p hp ht),
      fun p hp ht ↦ (ends hc p hp ht γ.target hg).mpr (h₁ p hp ht)⟩

end

end TDCSG.Continuation.AnalyticPath
