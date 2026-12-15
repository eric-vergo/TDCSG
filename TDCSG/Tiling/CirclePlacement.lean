/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Circle
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Placing finitely many circles and enumerating their intersections -/

@[expose] public noncomputable section

open Set Filter Metric
open scoped Topology

namespace TDCSG.Tiling.CirclePatterns

variable {I : Type}

/-- No third contact at a crossing and no second contact at a leftmost point. -/
structure Regular (c : I → ℂ) (r : ℝ) (s : Set I) : Prop where
  inj : InjOn c s
  left : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (c i - r) (c j) ≠ r
  triple : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → j ≠ k → i ≠ k →
    ∀ x, dist x (c i) = r → dist x (c j) = r → dist x (c k) ≠ r

private theorem avoid (p : ℂ) (r : ℝ) : ∀ᶠ z in residual ℂ, dist z p ≠ r := by
  change (sphere p r)ᶜ ∈ residual ℂ
  exact residual_of_dense_open isClosed_sphere.isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp (interior_sphere' p r))

private theorem avoid_old {s : Set I} (hs : s.Finite) {d : I → ℂ} {r : ℝ}
    (hd : Regular d r s) :
    ∀ᶠ z in residual ℂ, ∀ i ∈ s, z ≠ d i ∧ dist (z - r) (d i) ≠ r ∧
      dist (d i - r) z ≠ r ∧
      ∀ j ∈ s, i ≠ j → ∀ x, dist x (d i) = r → dist x (d j) = r → dist x z ≠ r := by
  refine (eventually_all_finite hs).mpr fun i hi ↦ ?_
  have hpair : ∀ᶠ z in residual ℂ, ∀ j ∈ s, i ≠ j →
      ∀ x, dist x (d i) = r → dist x (d j) = r → dist x z ≠ r := by
    refine (eventually_all_finite hs).mpr fun j hj ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    have hf := Smoothing.sphere_inter_sphere_finite (hd.inj.ne hi hj hij) r r
    filter_upwards [(eventually_all_finite hf).mpr (fun x _ ↦ avoid x r)] with z hz
    intro _ x hx hy
    rw [dist_comm]
    exact hz x ⟨hx, hy⟩
  filter_upwards [avoid (d i) 0, avoid (d i + r) r, avoid (d i - r) r, hpair]
    with z hz h₁ h₂ h₃
  refine ⟨by simpa using hz, ?_, by rwa [dist_comm], h₃⟩
  simpa only [← dist_sub_right z (d i + r) (r : ℂ), add_sub_cancel_right] using h₁

private theorem place_on (c : I → ℂ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) {s : Set I}
    (hs : s.Finite) : ∃ d : I → ℂ, Regular d r s ∧ ∀ i ∈ s, dist (d i) (c i) < ε := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨c, ⟨by simp, by simp, by simp⟩, by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨d, hd, hclose⟩ := ih
    obtain ⟨z, hz, hdist⟩ := (dense_of_mem_residual (avoid_old hs hd)).exists_dist_lt (c a) hε
    change ∀ i ∈ s, _ at hz
    let e := Function.update d a z
    have ea : e a = z := Function.update_self ..
    have es (i : I) (hi : i ∈ s) : e i = d i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ..
    refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [injOn_insert ha, ea]
      exact ⟨fun i hi j hj he ↦ hd.inj hi hj (by rwa [es i hi, es j hj] at he),
        fun ⟨i, hi, he⟩ ↦ (hz i hi).1 (he.symm.trans (es i hi))⟩
    · intro i hi j hj hne
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact (hne rfl).elim
      · rw [ea, es j hj]
        exact (hz j hj).2.1
      · rw [ea, es i hi]
        exact (hz i hi).2.2.1
      · rw [es i hi, es j hj]
        exact hd.left i hi j hj hne
    · intro i hi j hj k hk hij hjk hik x h₁ h₂ h₃
      rcases hi with rfl | hi <;> rcases hj with rfl | hj <;> rcases hk with rfl | hk
      all_goals try first | exact hij rfl | exact hjk rfl | exact hik rfl
      · rw [ea] at h₁
        rw [es j hj] at h₂
        rw [es k hk] at h₃
        exact (hz j hj).2.2.2 k hk hjk x h₂ h₃ h₁
      · rw [es i hi] at h₁
        rw [ea] at h₂
        rw [es k hk] at h₃
        exact (hz i hi).2.2.2 k hk hik x h₁ h₃ h₂
      · rw [es i hi] at h₁
        rw [es j hj] at h₂
        rw [ea] at h₃
        exact (hz i hi).2.2.2 j hj hij x h₁ h₂ h₃
      · rw [es i hi] at h₁
        rw [es j hj] at h₂
        rw [es k hk] at h₃
        exact hd.triple i hi j hj k hk hij hjk hik x h₁ h₂ h₃
    · intro i hi
      rcases hi with rfl | hi
      · rw [ea, dist_comm]
        exact hdist
      · rw [es i hi]
        exact hclose i hi

/-- The centers can be placed in general position inside any prescribed neighborhood. -/
theorem exists_regular [Finite I] {c : I → ℂ} {P : (I → ℂ) → Prop} (r : ℝ)
    (h : ∀ᶠ d in 𝓝 c, P d) : ∃ d, Regular d r univ ∧ P d := by
  let _ := Fintype.ofFinite I
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨d, hd, hclose⟩ := place_on c r hε (finite_univ (α := I))
  exact ⟨d, hd, he (mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun i ↦ hclose i trivial))⟩


private def oriented (a b x : ℂ) (r : ℝ) : Prop :=
  dist x a = r ∧ dist x b = r ∧ 0 ≤ ((x - a) / (b - a)).im

private theorem oriented_unique {a b x y : ℂ} {r : ℝ} (hab : a ≠ b)
    (hx : oriented a b x r) (hy : oriented a b y r) : x = y := by
  have hn := sub_ne_zero.mpr hab.symm
  have hs (p : ℂ) : (p - a) / (b - a) - 1 = (p - b) / (b - a) := by
    field_simp
    ring
  have h₀ : ‖(x - a) / (b - a)‖ = ‖(y - a) / (b - a)‖ := by
    rw [norm_div, norm_div, ← dist_eq_norm, ← dist_eq_norm y, hx.1, hy.1]
  have h₁ : ‖(x - a) / (b - a) - 1‖ = ‖(y - a) / (b - a) - 1‖ := by
    rw [hs, hs, norm_div, norm_div, ← dist_eq_norm, ← dist_eq_norm y, hx.2.1, hy.2.1]
  suffices x - a = y - a from sub_left_inj.mp this
  apply (div_left_inj₀ hn).mp
  rcases Smoothing.eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq h₀ h₁ with h | h
  · exact h
  · exact Complex.ext (by rw [h, Complex.conj_re])
      (by have h' := congrArg Complex.im h
          rw [Complex.conj_im] at h'
          linarith [hx.2.2, hy.2.2])

private def crossing (a b : ℂ) (r : ℝ) : ℂ := by
  classical
  exact if h : ∃ x, oriented a b x r then h.choose else 0

private theorem crossing_eq {a b x : ℂ} {r : ℝ} (hab : a ≠ b)
    (hx : oriented a b x r) : crossing a b r = x := by
  have h : ∃ z, oriented a b z r := ⟨x, hx⟩
  rw [crossing, dite_eq_left h]
  exact oriented_unique hab h.choose_spec hx

private theorem crossing_or {a b x : ℂ} {r : ℝ} (hne : a ≠ b)
    (ha : dist x a = r) (hb : dist x b = r) :
    crossing a b r = x ∨ crossing b a r = x := by
  rcases le_total 0 ((x - a) / (b - a)).im with hpos | hneg
  · exact .inl (crossing_eq hne ⟨ha, hb, hpos⟩)
  have he : (x - b) / (a - b) = 1 - (x - a) / (b - a) := by
    rw [← neg_sub b a]
    have hn := sub_ne_zero.mpr hne.symm
    field_simp
    ring
  exact .inr (crossing_eq hne.symm ⟨hb, ha, by simpa [he] using hneg⟩)

/-- One oriented crossing per ordered pair covers all double contacts. -/
theorem crossings [Fintype I] {c : I → ℂ} {r : ℝ} (h : Regular c r univ) :
    ∃ t : Finset ℂ, t.card ≤ Fintype.card I * (Fintype.card I - 1) ∧
      ∀ i j, i ≠ j → ∀ x, dist x (c i) = r → dist x (c j) = r → x ∈ t := by
  classical
  let f := fun q : I × I ↦ crossing (c q.1) (c q.2) r
  refine ⟨Finset.univ.offDiag.image f, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  intro i j hij x hi hj
  rcases crossing_or (h.inj.ne trivial trivial hij) hi hj with he | he
  · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, he⟩
  · exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ j, Finset.mem_univ i, hij.symm⟩, he⟩

/-- For separated pairs, enumerate only crossings between different sites. -/
theorem crossings_separated [Fintype I] {c : I × Bool → ℂ} {r : ℝ} (h : Regular c r univ)
    (hsep : ∀ i, 2 * r < dist (c (i, false)) (c (i, true))) :
    ∃ t : Finset ℂ, t.card ≤ Fintype.card I * (Fintype.card I - 1) * 4 ∧
      ∀ i j, i ≠ j → ∀ x, dist x (c i) = r → dist x (c j) = r → x ∈ t := by
  classical
  let f := fun q : (I × I) × Bool × Bool ↦
    crossing (c (q.1.1, q.2.1)) (c (q.1.2, q.2.2)) r
  refine ⟨(Finset.univ.offDiag ×ˢ Finset.univ).image f, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.offDiag_card, Finset.card_univ, Finset.card_univ,
      Nat.mul_sub_one, Fintype.card_prod, Fintype.card_bool]
  rintro ⟨i, b⟩ ⟨j, d⟩ hij x hi hj
  have hne : i ≠ j := by
    rintro rfl
    have ht := dist_triangle (c (i, b)) x (c (i, d))
    rw [dist_comm _ x, hi, hj] at ht
    cases b <;> cases d
    · exact hij rfl
    · linarith [hsep i]
    · rw [dist_comm] at ht
      linarith [hsep i]
    · exact hij rfl
  rcases crossing_or (h.inj.ne trivial trivial hij) hi hj with he | he
  · exact Finset.mem_image.mpr ⟨((i, j), b, d), by simp [hne], he⟩
  · exact Finset.mem_image.mpr ⟨((j, i), d, b), by simp [hne.symm], he⟩

end TDCSG.Tiling.CirclePatterns
