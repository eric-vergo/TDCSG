/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeCyclic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.GroupTheory.OrderOfElement
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Detecting cyclic holonomy by a centered power
-/

@[expose] public section

open Filter Set Topology Metric TDCSG.CriticalRadius TDCSG.Continuation.Element

namespace TDCSG.Continuation.Cyclic

noncomputable section

variable {n : ℕ} {c x : ℂ} {r : ℝ} {e d : Element}

/-- The full set of germs obtainable by continuing along loops. -/
def returns (e : Element) : Set Element :=
  {d | d.base = e.base ∧ Joined e d}

/-- An affine change of the dependent variable. -/
def affine (u b : ℂ) (z : ℂ) := u * z + b

theorem analytic_affine (u b z : ℂ) : AnalyticAt ℂ (affine u b) z :=
  (analyticAt_const.mul analyticAt_id).add analyticAt_const

def FiniteAffine (e : Element) : Prop :=
  (returns e).Finite ∧ ∀ d ∈ returns e, ∃ u b : ℂ, u ≠ 0 ∧ d = post (analytic_affine u b) e

def PowerReturns (n : ℕ) (c : ℂ) (e : Element) : Prop :=
  ∀ d ∈ returns e, post (analytic_coord n c) d = post (analytic_coord n c) e

private theorem turn_of_coord {w : ℂ} (hn : n ≠ 0) (h : coord n c w = coord n c x) :
    ∃ k : Fin n, w = turn n c k x := by
  unfold coord at h
  by_cases hx : x = c
  · subst x
    rw [sub_self, zero_pow hn] at h
    have hw := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, by simp [turn, hw]⟩
  let : NeZero n := ⟨hn⟩
  have hu : ((w - c) / (x - c)) ^ n = 1 := by
    rw [div_pow, h, div_self (pow_ne_zero _ (sub_ne_zero.mpr hx))]
  obtain ⟨k, hk, he⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hu
  exact ⟨⟨k, hk⟩, by rw [turn, he, div_mul_cancel₀ _ (sub_ne_zero.mpr hx), add_sub_cancel]⟩

/-- A power detects membership in a rotation orbit of germs even above its critical value. -/
theorem power_eq_iff (hn : n ≠ 0) :
    post (analytic_coord n c) d = post (analytic_coord n c) e ↔
      ∃ k : Fin n, d = post (analytic_turn n c k) e := by
  constructor
  · intro he
    rcases e with ⟨x, p⟩
    rcases d with ⟨y, q⟩
    have hb : y = x := congrArg Element.base he
    subst y
    obtain ⟨f, hf, rfl⟩ := p.exists_rep
    obtain ⟨g, hg, rfl⟩ := q.exists_rep
    change post _ (of hg) = post _ (of hf) at he
    rw [post_of, post_of] at he
    change ∃ k : Fin n, of hg = post (analytic_turn n c k) (of hf)
    simp only [post_of]
    have h : ∀ᶠ z in 𝓝[≠] x, ∃ k : Fin n, g z = turn n c k (f z) :=
      ((of_eq_iff.mp he).filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦ turn_of_coord hn hz
    obtain ⟨k, hk⟩ := frequently_exists.mp h.frequently
    exact ⟨k, of_eq_iff.mpr ((hg.frequently_eq_iff_eventually_eq
      ((analytic_turn n c k _).comp hf)).mp hk)⟩
  · rintro ⟨k, rfl⟩
    rcases e with ⟨x, p⟩
    obtain ⟨f, hf, rfl⟩ := p.exists_rep
    change post _ (post _ (of hf)) = post _ (of hf)
    simp only [post_of]
    exact of_eq_iff.mpr (Eventually.of_forall fun z ↦ coord_turn hn c k (f z))

/-- The exponent is unique modulo the order unless the starting germ is the constant center. -/
theorem turn_unique (hn : n ≠ 0) (he : e ≠ of (analyticAt_const (v := c) (x := e.base)))
    {i j : Fin n} (h : post (analytic_turn n c i) e = post (analytic_turn n c j) e) :
    i = j := by
  rcases e with ⟨x, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  change post _ (of hf) = post _ (of hf) at h
  rw [post_of, post_of] at h
  by_contra hij
  apply he
  change of hf = of (analyticAt_const (v := c) (x := x))
  apply of_eq_iff.mpr
  filter_upwards [of_eq_iff.mp h] with z hz
  by_contra hne
  exact hij (Fin.ext ((isPrimitiveRoot_factor hn).pow_inj i.isLt j.isLt
    (mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel hz))))

theorem strict_of_power_eq (hn : n ≠ 0) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hr : e.value ∈ ball c r) (he : post (analytic_coord n c) d = post (analytic_coord n c) e) :
    ∃ a : Motion n r e.value d.value, d = post a.analyticAt e := by
  obtain ⟨k, hk⟩ := (power_eq_iff hn).mp he
  obtain ⟨a, ha⟩ := (strict_active_iff_motion hn).mp (strict_turn hn hc hr k)
  have hv : turn n c k e.value = d.value :=
    (value_post _ _).symm.trans (congrArg Element.value hk.symm)
  suffices ∀ y, turn n c k e.value = y →
      ∃ b : Motion n r e.value y, d = post b.analyticAt e from this _ hv
  rintro _ rfl
  exact ⟨a, hk.trans (by congr 1; exact ha.symm)⟩

private theorem post_injective {u b : ℂ} (hu : u ≠ 0) :
    Function.Injective (post (analytic_affine u b)) := by
  suffices Function.LeftInverse (post (analytic_affine u⁻¹ (-u⁻¹ * b)))
      (post (analytic_affine u b)) from this.injective
  rintro ⟨x, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  change post _ (post _ (of hf)) = of hf
  simp only [post_of]
  apply of_eq_iff.mpr
  filter_upwards with z
  simp [Function.comp, affine, mul_add, hu]

private theorem permutation [Finite (returns e)] {u b : ℂ}
    (hu : u ≠ 0) (h : post (analytic_affine u b) e ∈ returns e) :
    ∃ σ : Equiv.Perm (returns e), ∀ d, (σ d).val = post (analytic_affine u b) d.val := by
  let F : returns e → returns e := fun d ↦ ⟨post (analytic_affine u b) d.val,
    d.property.1, h.2.trans (d.property.2.map (continuous_post _))⟩
  have hi : Function.Injective F := fun _ _ he ↦
    Subtype.ext (post_injective hu (b := b) (congrArg Subtype.val he))
  exact ⟨Equiv.ofBijective F hi.bijective_of_finite, fun _ ↦ rfl⟩

private theorem center_fixed [Fintype (returns e)] {u b : ℂ}
    {σ : Equiv.Perm (returns e)} (hσ : ∀ d, (σ d).val = post (analytic_affine u b) d.val) :
    affine u b ((∑ d : returns e, d.val.value) / Fintype.card (returns e)) =
      (∑ d : returns e, d.val.value) / Fintype.card (returns e) := by
  let : Nonempty (returns e) := ⟨⟨e, rfl, Joined.refl _⟩⟩
  have hn : (Fintype.card (returns e) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := Equiv.sum_comp σ fun d ↦ d.val.value
  simp only [hσ, value_post, affine, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold affine
  field_simp
  linear_combination h

private theorem iterate_post {u b : ℂ} {σ : Equiv.Perm (returns e)}
    (hσ : ∀ d, (σ d).val = post (analytic_affine u b) d.val)
    (hc : affine u b c = c) (d : returns e) (m : ℕ) :
    ((σ ^ m) d).val = post (analytic_affine (u ^ m) (c - u ^ m * c)) d.val := by
  induction m with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply]
    generalize d.val = a
    rcases a with ⟨x, p⟩
    obtain ⟨f, hf, rfl⟩ := p.exists_rep
    change of hf = post _ (of hf)
    rw [post_of]
    exact of_eq_iff.mpr (Eventually.of_forall fun z ↦ by simp [affine])
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
    generalize d.val = a
    rcases a with ⟨x, p⟩
    obtain ⟨f, hf, rfl⟩ := p.exists_rep
    change post _ (post _ (of hf)) = post _ (of hf)
    simp only [post_of]
    apply of_eq_iff.mpr
    filter_upwards with z
    simp only [Function.comp_apply, affine, pow_succ'] at hc ⊢
    linear_combination hc

private theorem slope_or_constant [Finite (returns e)] {u b : ℂ} {σ : Equiv.Perm (returns e)}
    (hσ : ∀ d, (σ d).val = post (analytic_affine u b) d.val)
    (hc : affine u b c = c) :
    u ^ Nat.card (Equiv.Perm (returns e)) = 1 ∨
      e = of (analyticAt_const (v := c) (x := e.base)) := by
  have h := iterate_post hσ hc ⟨e, rfl, Joined.refl _⟩ (Nat.card (Equiv.Perm (returns e)))
  rw [pow_card_eq_one', Equiv.Perm.one_apply] at h
  generalize Nat.card (Equiv.Perm (returns e)) = m at h ⊢
  refine or_iff_not_imp_left.mpr fun hu ↦ ?_
  rcases e with ⟨x, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  change of hf = post _ (of hf) at h
  rw [post_of] at h
  change of hf = of (analyticAt_const (v := c) (x := x))
  apply of_eq_iff.mpr
  filter_upwards [of_eq_iff.mp h] with z hz
  simp only [Function.comp_apply, affine] at hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (u ^ m - 1) * (f z - c) = 0 by linear_combination -hz)).resolve_left
  exact sub_ne_zero.mpr hu

/-- A finite family of affine branch changes is exactly the situation in which a single
centered power returns unchanged around every loop admitting continuation of the germ. -/
theorem finiteAffine_iff_powerReturns :
    FiniteAffine e ↔ ∃ n : ℕ, n ≠ 0 ∧ ∃ c : ℂ, PowerReturns n c e := by
  classical
  constructor
  · rintro ⟨hfin, ha⟩
    let : Fintype (returns e) := hfin.fintype
    let n := Nat.card (Equiv.Perm (returns e))
    let c := (∑ d : returns e, d.val.value) / (Fintype.card (returns e) : ℂ)
    have hn : n ≠ 0 := Nat.card_pos.ne'
    refine ⟨n, hn, c, fun d hd ↦ ?_⟩
    obtain ⟨u, b, hu, rfl⟩ := ha d hd
    obtain ⟨σ, hσ⟩ := permutation hu hd
    have hc : u * c + b = c := center_fixed hσ
    rcases slope_or_constant hσ hc with hp | he
    · apply (power_eq_iff hn).mpr
      let : NeZero n := ⟨hn⟩
      obtain ⟨k, hk, he⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hp
      have h : affine u b = turn n c k := by
        funext z
        rw [affine, turn, he]
        linear_combination hc
      exact ⟨⟨k, hk⟩, by congr 1⟩
    · have h : post (analytic_affine u b) e = e := by
        nth_rw 1 [he]
        rw [post_of]
        exact (of_eq_iff.mpr (Eventually.of_forall fun _ ↦ hc)).trans he.symm
      rw [h]
  · rintro ⟨n, hn, c, h⟩
    have ht (d : Element) (hd : d ∈ returns e) := (power_eq_iff hn).mp (h d hd)
    refine ⟨(finite_range (fun k : Fin n ↦ post (analytic_turn n c k) e)).subset ?_, ?_⟩
    · intro d hd
      obtain ⟨k, hk⟩ := ht d hd
      exact ⟨k, hk.symm⟩
    · intro d hd
      obtain ⟨k, hk⟩ := ht d hd
      refine ⟨Letter.factor n .a ^ (k : ℕ), c - Letter.factor n .a ^ (k : ℕ) * c,
        pow_ne_zero _ ((isPrimitiveRoot_factor hn).ne_zero hn), hk.trans ?_⟩
      congr 1
      funext z
      unfold affine turn
      ring

/-- Apply the power test directly to a path of germs. -/
theorem PowerReturns.loop (h : PowerReturns n c e) (hn : n ≠ 0)
    (s : Path e d) (hb : d.base = e.base) :
    ∃ k : Fin n, d = post (analytic_turn n c k) e :=
  (power_eq_iff hn).mp (h d ⟨hb, ⟨s⟩⟩)

/-- Strict realization for every branch reached above the starting point. -/
theorem PowerReturns.strict (h : PowerReturns n c e) (hn : n ≠ 0)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hr : e.value ∈ ball c r)
    (hd : d ∈ returns e) : ∃ a : Motion n r e.value d.value, d = post a.analyticAt e :=
  strict_of_power_eq hn hc hr (h d hd)

end

end TDCSG.Continuation.Cyclic
