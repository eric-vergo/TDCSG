/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Boundary tests for the cubic exchange

At a double seam two legal paths merge after different first moves.
Forward marks can approach the omitted corner while retaining rational rank three.
-/

noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus.Review

open Set Submodule Filter Physics.SpinMask Walls.MixedSpelling
open scoped Topology

variable {n : ℕ} {a s : ℝ} {p v w : ℂ} {W : Bool × Bool → Word}

/-- A two-step endpoint test misses a wrong first move. -/
def Collision (n : ℕ) (s : ℝ) (p v w : ℂ) (a : ℝ) (W : Bool × Bool → Word) : Prop :=
  let z := p + (1 - a) • v + (1 - a ^ 2) • w
  let u := W (true, true)
  let t := W (false, false)
  z ∈ tile p v w ∧ point n n u z = p ∧ point n n t z = p + v + w ∧
    point n n t z ∉ tile p v w ∧ Active n n s (u ++ t) z ∧ Active n n s (t ++ u) z ∧
    point n n (u ++ t) z = point n n (t ++ u) z ∧ point n n (t ++ u) z ∈ tile p v w

/-- Even a subsequence converging to the missing vertex can recover all three generators. -/
def Corner (a : ℝ) (p v w : ℂ) : Prop :=
  let M := mark a (a ^ 2) p v w
  p + v + w ∉ range M ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
    Tendsto (M ∘ f) atTop (𝓝 (p + v + w)) ∧
    span ℚ (CubicItinerary.jumps M f) = span ℚ {v, w, a • v + a ^ 2 • w} ∧
    Module.finrank ℚ (span ℚ (CubicItinerary.jumps M f)) = 3

/-- One placement passes the physical and subsequence tests together. -/
def Test (s ε : ℝ) : Prop :=
  let a := CubicItinerary.alpha ^ 2
  ∃ v w W, ‖v‖ + ‖w‖ < ε ∧ Placed 7 s 0 v w a W ∧ Function.Injective W ∧
    Collision 7 s 0 v w a W ∧ Corner a 0 v w ∧
    range (mark a (a ^ 2) 0 v w) ⊂ orbit 7 7 s s 0

/-- The four indices have distinct words, even if distinguished only by their action at zero. -/
theorem distinct (h : Placed n s p v w a W) : Function.Injective W := by
  intro b c he
  have he' := congrArg (fun u ↦ point n n u 0) he
  simp only [h.shift, zero_add] at he'
  have hz : (step a b.1 - step a c.1) • v + (step (a ^ 2) b.2 - step (a ^ 2) c.2) • w = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, he', sub_self]
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.mp h.independent _ _ hz
  have aux {u : ℝ} {i j : Bool} (e : step u i - step u j = 0) : i = j := by
    cases i <;> cases j <;> simp [step] at e ⊢
  exact Prod.ext (aux hx) (aux hy)

/-- The double wrap returns to the base. Omitting it gives another legal route. -/
theorem seam (h : Placed n s p v w a W) : Collision n s p v w a W := by
  have hx : 1 - a ∈ Ico 0 1 := ⟨sub_nonneg.mpr h.angle.2.le, sub_lt_self _ h.angle.1⟩
  have hy : 1 - a ^ 2 ∈ Ico 0 1 :=
    ⟨sub_nonneg.mpr (pow_lt_one₀ h.angle.1.le h.angle.2 (by decide)).le,
      sub_lt_self _ (pow_pos h.angle.1 _)⟩
  let z := p + (1 - a) • v + (1 - a ^ 2) • w
  have hu : point n n (W (true, true)) z = p := by
    simp only [h.shift, z, step, ite_true, sub_smul, one_smul]
    abel
  have ht : point n n (W (false, false)) z = p + v + w := by
    simp only [h.shift, z, step, Bool.false_eq_true, ite_false, sub_smul, one_smul]
    abel
  have legal (b) : Active n n s (W b) z :=
    h.active _ _ _ ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩
  refine ⟨⟨_, hx, _, hy, rfl⟩, hu, ht, ?_, Active.append ?_ (legal _),
    Active.append ?_ (legal _), ?_, ?_⟩
  · rw [h.return_iff hx hy]
    simp [branch]
  · rw [ht]
    simpa using h.active (true, true) 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  · rw [hu]
    simpa using h.active (false, false) 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  · rw [point_append, point_append, h.shift, h.shift, h.shift, h.shift]
    abel
  · rw [point_append, hu, h.shift, ← add_assoc]
    exact ⟨a, ⟨h.angle.1.le, h.angle.2⟩, a ^ 2,
      ⟨sq_nonneg _, pow_lt_one₀ h.angle.1.le h.angle.2 (by decide)⟩, rfl⟩

/-- The opposite corner is missed by every mark, yet even a sequence converging there
retains the full rank. -/
theorem corner (h : Placed n s p v w a W)
    (hi : LinearIndependent ℚ ![(1 : ℝ), a, a ^ 2]) : Corner a p v w := by
  let M := mark a (a ^ 2) p v w
  have hout : p + v + w ∉ range M := by
    obtain ⟨-, -, he, hn, -⟩ := seam h
    rw [he] at hn
    rintro ⟨i, hi⟩
    exact hn ⟨_, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      _, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hi⟩
  have hc : MapClusterPt (p + v + w) atTop M := by
    apply mapClusterPt_atTop_iff_forall_mem_closure.mpr
    intro i
    have hd : p + v + w ∈ closure (range M) := by
      simpa [M] using dense_marks hi p v w (x := 1) (y := 1)
        ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    have hs : range M ⊆ M '' Iio i ∪ M '' Ici i := by
      rintro _ ⟨j, rfl⟩
      exact (lt_or_ge j i).imp (fun hj ↦ ⟨j, hj, rfl⟩) (fun hj ↦ ⟨j, hj, rfl⟩)
    have hu := closure_mono hs hd
    rw [closure_union, ((finite_Iio i).image M).isClosed.closure_eq] at hu
    exact hu.resolve_left fun hh ↦ hout (image_subset_range _ _ hh)
  obtain ⟨f, hf, ht⟩ := hc.tendsto_subseq
  exact ⟨hout, f, hf, ht, span_jumps hi _ _ _ hf, (full hi h.independent).2 _ hf⟩

/-- The physical orbit contains even the vertex omitted from the sequence. -/
theorem proper (h : Placed n s p v w a W) (hn : n ≠ 0)
    (hi : LinearIndependent ℚ ![(1 : ℝ), a, a ^ 2]) :
    range (mark a (a ^ 2) p v w) ⊂ orbit n n s s p := by
  have hm : n.lcm n ≠ 0 := by simpa
  obtain ⟨-, hu, ht, -, -⟩ := seam h
  have hx : 1 - a ∈ Icc 0 1 := ⟨sub_nonneg.mpr h.angle.2.le, sub_le_self _ h.angle.1.le⟩
  have hy : 1 - a ^ 2 ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (pow_lt_one₀ h.angle.1.le h.angle.2 (by decide)).le,
      sub_le_self _ (sq_nonneg _)⟩
  have mem (b) := IntervalTrap.mem_orbit_of_active hm (h.active b _ _ hx hy)
  have hp := mem (true, true)
  rw [hu] at hp
  refine ⟨h.orbit hn, fun hsub ↦ (corner h hi).1 (hsub ?_)⟩
  rw [orbit_eq_of_mem hp, ← ht]
  exact mem (false, false)

/-- Test the square of the sevenfold trace slope at every allowed radius and scale. -/
theorem seven_square (hs : 1.623576155884372 < s) {ε : ℝ} (hε : 0 < ε) : Test s ε := by
  let a := CubicItinerary.alpha
  obtain ⟨ha, hi, hk⟩ := CubicItinerary.alpha_spec
  have hirr : Irrational (a ^ 2) := by
    by_contra h
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
    have he : ∑ i, (![-q, 0, 1] i) • (![(1 : ℝ), a, a ^ 2] i) = 0 := by
      simp [Fin.sum_univ_three, Rat.smul_def, hq]
    exact one_ne_zero (show (1 : ℚ) = 0 from
      Fintype.linearIndependent_iff.mp (powers (by decide) (by decide) ha hk) _ he 2)
  have hfield : ((a ^ 2 : ℝ) : ℂ) ∈ cyclotomicField 7 := by
    rw [Complex.ofReal_pow]
    exact pow_mem hk _
  obtain ⟨v, w, W, hb, h⟩ := seven _ hirr
    ⟨pow_pos hi.1 _, pow_lt_one₀ hi.1.le hi.2 (by decide)⟩ hfield s hs ε hε
  have hp := powers (by decide) (by decide) hirr hfield
  exact ⟨v, w, W, hb, h, distinct h, seam h, corner h hp, proper h (by decide) hp⟩

#print axioms distinct
#print axioms seam
#print axioms corner
#print axioms proper
#print axioms seven_square
#print axioms directions
#print axioms at_seed
#print axioms trichotomy
#print axioms Placed.dense_orbit

end TDCSG.CriticalRadius.Sturmian.CubicTorus.Review
