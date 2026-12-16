/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks on interval placements, erasure and arrival cost -/

noncomputable section

namespace TDCSG.GeometryCostReview

open Set Filter Metric CriticalRadius CriticalRadius.IntervalTrap CriticalRadius.Sturmian
open Physics.SpinMask Walls.MixedSpelling Suspension Physics.Code Tiling.Distance Tiling.FactorLeak
open Five.Label Tiling.Rhombs Five Five.EdgeTranscript Five.PricedEdge Scan
open scoped ComplexConjugate goldenRatio Topology

/-- Signed steps of a two-cell rotation. -/
def steps (a : ℝ) (b : Bool) := if b then a - 1 else a

/-- Coefficients of the two logical coordinate vectors. -/
def axes (b c : Bool) : ℂ := if b = c then 1 else 0

local notation "r₅" => (5 / 2 : ℝ)

private theorem realizable {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) (hf : (a : ℂ) ∈ cyclotomicField (m.lcm n)) :
    ∃ (r : ℝ) (v : ℂ) (w : Bool → Word) (l u : Bool → ℝ),
      Certificate m n r 0 v 1 l u (steps a) w := by
  obtain ⟨v, w, hv, -, hw⟩ := spell_mixed_pair hm hn ha.1 hf
  let l (i : Bool) : ℝ := if i then 1 - a else 0
  let u (i : Bool) : ℝ := if i then 1 else 1 - a
  let r := ‖v‖ + 2 * ((w false).length + ((w true).length : ℝ))
  have valid (i : Bool) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Active m n r (w i) (0 + x • v) := by
    rw [zero_add]
    have h : ‖x • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2
    apply active_of_cost
    have hp := norm_point (m := m) (n := n) (w i) (x • v)
    unfold r
    cases i <;> dsimp at * <;>
      linarith [Nat.cast_nonneg (α := ℝ) (w false).length,
        Nat.cast_nonneg (α := ℝ) (w true).length]
  have inside (i : Bool) : 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 1 := by
    cases i <;> simp [l, u, ha.1.le, ha.2.le]
  refine ⟨r, v, w, l, u, zero_lt_one, hv, inside, ?_, ?_, hw, ?_, ?_⟩
  · intro x hx
    rcases le_total x (1 - a) with h | h
    · exact ⟨false, hx.1, h⟩
    · exact ⟨true, h, hx.2⟩
  · intro i
    cases i <;> constructor <;> simp only [l, u, steps, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [ha.1, ha.2]
  · exact fun i ↦ valid i _ ⟨(inside i).1, (inside i).2.1.trans (inside i).2.2⟩
  · exact fun i ↦ valid i _ ⟨(inside i).1.trans (inside i).2.1, (inside i).2.2⟩

/-- Each branch moves every point of its cell, yet every full disk orbit is finite. -/
theorem cancelling_pair :
    ∃ (r : ℝ) (v : ℂ) (w : Bool → Word) (l u : Bool → ℝ),
      Certificate 2 2 r 0 v 1 l u (steps (1 / 2)) w ∧
      (∀ b, steps (1 / 2) b ≠ 0) ∧ ¬ Escapes (steps (1 / 2)) ∧
      ∀ p, (orbit 2 2 r r p).Finite := by
  obtain ⟨r, v, w, l, u, h⟩ := realizable (a := 1 / 2) (by constructor <;> norm_num)
    (m := 2) (n := 2) (by decide) (by decide) (by push_cast; exact div_mem (one_mem _) (by simp))
  refine ⟨r, v, w, l, u, h, ?_, ?_, fun p ↦ Set.not_infinite.mp
    fun hi ↦ lt_irrefl _ (two_lt_of_infinite_orbit hi)⟩
  · intro b
    cases b <;> norm_num [steps]
  · intro he
    exact he [false, true] (by simp) (by norm_num [steps])

private theorem escapes_alpha : Escapes (steps alpha) := by
  have hw (l : List Bool) :
      (l.map (steps alpha)).sum = l.length * alpha - (l.count true : ℝ) := by
    induction l with
    | nil => simp
    | cons b l ih => cases b <;> simp [ih, steps] <;> ring
  intro l hl he
  rw [hw] at he
  exact (alpha_irrational.natCast_mul (m := l.length) (by simpa)).ne_nat _
    (sub_eq_zero.mp he)

/-- The shortest possible carrier in these units has length one. -/
private theorem carrier_bound {r T : ℝ} {v p : ℂ} {w : Bool → Word} {l u : Bool → ℝ}
    (H : Certificate 3 5 r p v T l u (steps alpha) w) : 1 ≤ T := by
  have hl := (H.lands true).1
  have hu := (H.lands false).2
  simp only [steps, Bool.false_eq_true, ↓reduceIte] at hl hu
  by_contra! ht
  obtain ⟨x, hx, hy⟩ := exists_between (show u false < l true by linarith)
  obtain ⟨i, hi⟩ := H.cover x
    ⟨((H.inside false).1.trans (H.inside false).2.1).trans hx.le,
      hy.le.trans ((H.inside true).2.1.trans (H.inside true).2.2)⟩
  cases i
  · exact hx.not_ge hi.2
  · exact hy.not_ge hi.1

/-- An attained placement at genuinely different orders. The whole unit interval
survives the minimization over arbitrary lengths and arbitrary closed cuts. -/
theorem mixed_minimum :
    ∃ (R : ℝ) (v : ℂ) (w : Bool → Word), IsAlgebraic ℚ R ∧
      IsLeast {s | ∃ p T l u, Certificate 3 5 s p v T l u (steps alpha) w} R ∧
      ∃ p : ℂ, ∀ x ∈ Icc (0 : ℝ) 1, (orbit 3 5 R R (p + x • v)).Infinite := by
  have hN : Nat.lcm 3 5 ≠ 0 := by decide
  obtain ⟨r, v, w, l, u, h⟩ := realizable alpha_mem_Ioo (m := 3) (n := 5)
    (by decide) (by decide) ((alpha_mem_iff hN).mpr (by decide))
  obtain ⟨R, hR, ⟨p, T, f, g, H⟩, least⟩ := h.minimum hN escapes_alpha
  refine ⟨R, v, w, hR, ⟨⟨p, T, f, g, H⟩, ?_⟩, p, fun x hx ↦
    H.infinite_orbit hN escapes_alpha ⟨hx.1, hx.2.trans (carrier_bound H)⟩⟩
  rintro s ⟨q, S, a, b, hs⟩
  exact least s q S a b hs

section Erasure

variable {n : ℕ} {L B : Type} [Fintype L] [Fintype B]

private theorem columns {U : Bool → Bool → ℂ} (h : ∀ b c, overlap (U b) (U c) = axes b c)
    (i j : Bool) : conj (U false i) * U false j + conj (U true i) * U true j = axes i j := by
  let M : Matrix Bool Bool ℂ := Matrix.of U
  let N : Matrix Bool Bool ℂ := Matrix.of fun i j ↦ conj (U j i)
  have he : N * M = 1 := by
    apply mul_eq_one_comm.mp
    ext i j
    simpa [M, N, Matrix.mul_apply, Matrix.one_apply, overlap, axes, mul_comm, eq_comm] using h j i
  simpa [M, N, Matrix.mul_apply, Matrix.one_apply, axes, add_comm] using
    congrArg (fun A : Matrix Bool Bool ℂ ↦ A i j) he

/-- The witness basis can affect the bit gap, but the coherent test itself is
invariant for every decoder, even before imposing any support condition. -/
theorem basis_independent (V : L → (Fin n → Bool) → ℂ) (i j : L) (U : Bool → Bool → ℂ)
    (h : ∀ b c, overlap (U b) (U c) = axes b c) (k : Fin n)
    (D : Decoder L ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) B) :
    infidelity V i j U k D = infidelity V i j axes k D := by
  have linear (c : Bool → ℂ) (b : Bool) :
      slice (mix (V i) (V j) c) k b =
        c false • slice (V i) k b + c true • slice (V j) k b := rfl
  unfold infidelity
  apply congrArg (fun s : ℝ ↦ 1 - s / 4)
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (fun z : EuclideanSpace ℂ B ↦ ‖z‖ ^ 2)
  ext t : 1
  have h₀ := columns h false false
  have h₁ := columns h false true
  have h₂ := columns h true false
  have h₃ := columns h true true
  simp only [axes, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h₀ h₁ h₂ h₃
  simp only [Tiling.FactorLeak.project, WithLp.toLp_ofLp, linear, map_smul, map_add, axes,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, map_one, map_zero, zero_smul, one_smul,
    add_zero, zero_add, zero_mul, one_mul, PiLp.add_apply]
  let x := D (slice (V i) k b)
  let y := D (slice (V j) k b)
  change conj (U false false) * (U false false * x.snd (i, t) + U false true * y.snd (i, t)) +
    conj (U false true) * (U false false * x.snd (j, t) + U false true * y.snd (j, t)) +
    (conj (U true false) * (U true false * x.snd (i, t) + U true true * y.snd (i, t)) +
    conj (U true true) * (U true false * x.snd (j, t) + U true true * y.snd (j, t))) =
    x.snd (i, t) + y.snd (j, t)
  linear_combination x.snd (i, t) * h₀ + y.snd (i, t) * h₁ + x.snd (j, t) * h₂ +
    y.snd (j, t) * h₃

/-- The lower bound applies to the canonical entangled state of the pair. -/
theorem fixed_test [DecidableEq L] {a : ℝ} {V : L → (Fin n → Bool) → ℂ} {i j : L}
    (h : IsCode V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hs : ∀ l w, V l w ≠ 0 → Mechanical a w) (hne : i ≠ j) :
    ∃ k : Fin n, ∀ (E : Type) [Fintype E]
      (D : Decoder L ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) E),
      1 / ((n : ℝ) * (n + 1)) ^ 2 ≤ infidelity V i j axes k D := by
  obtain ⟨U, k, hu, -, H⟩ := obstruction h ha hs hne
  exact ⟨k, fun E _ D ↦ (H E D).trans_eq (basis_independent V i j U hu k D)⟩

/-- A deterministic decoder sends the survivor to its environment and outputs zero. -/
def reset (R : Type) [Fintype R] : Decoder Bool R R where
  toFun x := WithLp.toLp 2 (0, WithLp.toLp 2 fun t ↦ if t.1 then 0 else x t.2)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
    · ext ⟨b, t⟩ : 1
      cases b <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
    · ext ⟨b, t⟩ : 1
      cases b <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- Returning a fixed pure qubit passes the entangled test with probability one quarter.
This includes an empty survivor and does not require mechanical support. -/
theorem reset_loss {V : Bool → (Fin n → Bool) → ℂ} (h : IsCode V) (k : Fin n) :
    infidelity V false true axes k (reset _) = 3 / 4 := by
  have he (b : Bool) :
      Tiling.FactorLeak.project (reset _) false true (axes false)
        (slice (mix (V false) (V true) (axes false)) k b).ofLp +
      Tiling.FactorLeak.project (reset _) false true (axes true)
        (slice (mix (V false) (V true) (axes true)) k b).ofLp =
      slice (V false) k b := by
    ext t : 1
    simp [Tiling.FactorLeak.project, reset, axes, mix, slice, branch]
  have ht : ‖slice (V false) k true‖ ^ 2 + ‖slice (V false) k false‖ ^ 2 = 1 := by
    rw [slice_sq, slice_sq, ← Finset.sum_add_distrib,
      ← total_mass (show overlap (V false) (V false) = 1 by simp [h false false])]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    cases w k <;> simp
  rw [infidelity, Fintype.sum_bool, he, he, ht]
  norm_num

/-- The computational basis of one physical qubit. -/
def bitCode (i : Bool) (w : Fin 1 → Bool) : ℂ := axes i (w 0)

/-- With the only site lost, no decoder can beat the fixed pure output. -/
theorem bit_optimal (D : Decoder Bool ({l : Fin 1 // l ∉ ({0} : Finset _)} → Bool) B) :
    3 / 4 ≤ infidelity bitCode false true axes 0 D := by
  let x : EuclideanSpace ℂ ({l : Fin 1 // l ∉ ({0} : Finset _)} → Bool) :=
    slice (bitCode false) 0 false
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [slice_sq, Fintype.sum_eq_single (fun _ ↦ false)]
    · simp [bitCode, axes]
    · intro w hw
      have h : w 0 ≠ false := fun he ↦ hw (by funext i; rw [Subsingleton.elim i 0, he])
      simp [h]
  have he (b : Bool) :
      Tiling.FactorLeak.project D false true (axes false)
        (slice (mix (bitCode false) (bitCode true) (axes false)) 0 b).ofLp +
      Tiling.FactorLeak.project D false true (axes true)
        (slice (mix (bitCode false) (bitCode true) (axes true)) 0 b).ofLp =
      WithLp.toLp 2 (fun t ↦ (D x).snd (b, t)) := by
    have hs (c : Bool) :
        slice (mix (bitCode false) (bitCode true) (axes c)) 0 b = if c = b then x else 0 := by
      ext t : 1
      cases c <;> cases b <;>
        simp [x, mix, bitCode, axes, slice, branch, Tiling.Distance.split,
          Equiv.piEquivPiSubtypeProd_symm_apply]
    ext t : 1
    cases b <;> simp [Tiling.FactorLeak.project, hs, axes]
  have ht : ‖(D x).snd‖ ^ 2 ≤ 1 := by
    rw [← hx, ← D.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [infidelity]
  simp only [he, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at ht ⊢
  linarith

/-- The one-site identity code meets the hypotheses with slope one half. -/
theorem one_site :
    IsCode bitCode ∧ Obstruction bitCode false true ∧
      infidelity bitCode false true axes 0 (reset _) = 3 / 4 := by
  have h : IsCode bitCode := by
    intro i j
    unfold overlap
    rw [Fintype.sum_eq_single (fun _ ↦ i)]
    · simp [bitCode, axes, eq_comm]
    · intro w hw
      have hn : i ≠ w 0 := fun he ↦ hw (by funext k; rw [Subsingleton.elim k 0, he])
      simp [bitCode, axes, hn]
  refine ⟨h, obstruction h (a := 1 / 2) (by constructor <;> norm_num) ?_
    (by decide), reset_loss h 0⟩
  intro _ w _
  refine ⟨if w 0 then 1 / 2 else 0, fun k ↦ ?_⟩
  rw [Subsingleton.elim k 0]
  cases hw : w 0 <;> norm_num [bit]

end Erasure

/-- The minimum is attained at the displayed length, including at zero. -/
theorem shortest_route {r : ℝ} {a : ℂ} (ha : a ∈ orbit 5 5 r r 0) :
    IsLeast {n : ℕ | ∃ w : List Letter, w.length = n ∧ applyWord 5 r w 0 = a}
      (zeroCost ha) := by
  obtain ⟨w, hw, he⟩ := mem_depthImage_zeroCost ha
  refine ⟨⟨w, hw.antisymm (zeroCost_le ha ⟨w, le_rfl, he⟩), he⟩, ?_⟩
  rintro n ⟨u, rfl, hu⟩
  exact zeroCost_le ha ⟨u, le_rfl, hu⟩

/-- Every distinct zero-orbit point within the sufficient radius for matching
records has a large minimum cost. No golden shift or vertex hypothesis is needed. -/
theorem near_cost {a b : ℂ} (ha : a ∈ orbit 5 5 r₅ r₅ 0) (hb : b ∈ orbit 5 5 r₅ r₅ 0)
    (N : ℕ) (h : 550 * ((zeroCost ha : ℝ) + N + 1) ^ 2 * dist a b < 1) (hne : a ≠ b) :
    Same 5 r₅ N a b ∧ 274 * (zeroCost ha + N + 1) ^ 2 < zeroCost hb := by
  have x := mem_depthImage_zeroCost ha
  refine ⟨same_of_depthImage x h, ?_⟩
  have ht := endpoint_separation x (mem_depthImage_zeroCost hb) hne
  have hd := lt_of_mul_lt_mul_right (h.trans_le ht) dist_nonneg
  have hc : longChord ≤ 2 := by
    nlinarith [longChord_sq, Real.goldenRatio_lt_two, longChord_pos]
  have hs := hd.trans_le (mul_le_mul_of_nonneg_right hc (by positivity))
  have hx : (zeroCost ha : ℝ) ≤ ((zeroCost ha : ℝ) + N + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (zeroCost ha), Nat.cast_nonneg (α := ℝ) N,
      sq_nonneg ((zeroCost ha : ℝ) + N)]
  have hlt : 274 * ((zeroCost ha : ℝ) + N + 1) ^ 2 < zeroCost hb := by linarith
  exact_mod_cast hlt

private theorem expensive {r : ℝ} {a : ℂ} (ha : a ∈ orbit 5 5 r r 0) (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ hb : a + chordScale j ∈ orbit 5 5 r r 0, M < zeroCost hb := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio
  filter_upwards [ht.eventually (eventually_gt_atTop ((zeroCost ha : ℝ) + M))] with j hj
  intro hb
  have h := shifted_zeroCost_scale (mem_depthImage_zeroCost ha) hb
  have h' : (M : ℝ) < zeroCost hb := by
    linarith [pow_pos Real.goldenRatio_pos j]
  exact_mod_cast h'

/-- Fix an actual side and its transport first. Both shifted endpoints can cost more
than any prescribed budget while every query of prescribed depth still agrees. -/
theorem costly_collision (m : ℕ) :
    ∃ z y : ℂ, PenroseEdge m z y ∧
      ∀ᶠ k : ℕ in atTop,
        let a := chordScale k * z
        let b := chordScale k * y
        ∃ w : List Letter, a ≠ b ∧ WordValid 5 r₅ w a a ∧ applyWord 5 r₅ w a = b ∧
          ∀ N M : ℕ, ∀ᶠ j : ℕ in atTop,
            let h := chordScale j
            ∃ H : Collision r₅ N ((chordScale k * ·) '' penroseSide m) a b h,
              M < zeroCost H.1.1.1 ∧ M < zeroCost H.2.1.1.1 ∧
              WordValid 5 r₅ w (a + h) (a + h) ∧ applyWord 5 r₅ w (a + h) = b + h := by
  obtain ⟨t, z, i, l, -, -, -, he, hs⟩ := PricedEdge.exists_placed_edge m
  refine ⟨z, _, he, ?_⟩
  filter_upwards [hs] with k hk
  obtain ⟨ha, hb, w, -, -, hne, hv, hw, hh⟩ := hk
  refine ⟨w, hne, hv, hw, ?_⟩
  intro N M
  let a := chordScale k * z
  let b := chordScale k * (z + dir i)
  let C := 550 * (((max (zeroCost ha.1) (zeroCost hb.1) : ℕ) : ℝ) +
    (max N w.length : ℕ) + 1) ^ 2
  have hcore : 0 < r₅ - criticalRadius 5 - max ‖a‖ ‖b‖ := by
    apply sub_pos.mpr
    rw [max_lt_iff]
    exact ⟨by simpa [a, mem_ball] using ha.2, by simpa [b, mem_ball] using hb.2⟩
  have small := tendsto_chordScale.norm.eventually_lt_const
    (show ‖(0 : ℂ)‖ < r₅ - criticalRadius 5 - max ‖a‖ ‖b‖ by rwa [norm_zero])
  have bits : ∀ᶠ j : ℕ in atTop, C * ‖chordScale j‖ < 1 :=
    (tendsto_chordScale.norm.const_mul C).eventually_lt_const (by simp)
  filter_upwards [small, bits, eventually_ge_atTop (k + 3), expensive ha.1 M,
    expensive hb.1 M] with j hj hj' hj'' h₁ h₂
  obtain ⟨hc, hvalid, hmove⟩ := hh j N hj (golden_clearance_of_index hj'') hj'
  exact ⟨⟨hc.1, hc.2.1, fun u hu ↦ hc.2.2.1 u (hu.trans (le_max_left ..)),
    fun u hu ↦ hc.2.2.2 u (hu.trans (le_max_left ..))⟩, h₁ _, h₂ _, hvalid, hmove⟩

#print axioms mixed_minimum
#print axioms cancelling_pair
#print axioms Certificate.isAlgebraic_firstRadius
#print axioms Certificate.cancellation_seven
#print axioms basis_independent
#print axioms fixed_test
#print axioms bit_optimal
#print axioms one_site
#print axioms reset_loss
#print axioms record_obstruction
#print axioms hull_obstruction
#print axioms near_cost
#print axioms shortest_route
#print axioms costly_collision
#print axioms shifted_zeroCost_scale_upper

end TDCSG.GeometryCostReview
