/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.OrbitDimensionCover
public import TDCSG.CriticalRadius.FixedLensRim
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TDCSG.CriticalRadius.DenseCosetOrders
import TDCSG.Finiteness

/-!
# Infinite disk orbits and switching sites

We use a graph of actual points, so a simple ray never counts two
different frames evaluating to the same point. Whole rotation powers
cost one step. The argument allows independent left and right radii.
-/

@[expose] public section

open MeasureTheory Metric Set Relation
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.FixedLens

namespace TDCSG.CriticalRadius.OrbitDimension

variable {m n : ℕ} {p : ℂ} {r s : ℝ} {V : Set ℂ}

/-- A simple path with successive sites related by single-center blocks
has the cyclotomic displacement bound. -/
theorem exists_colored (hN : m.lcm n ≠ 0) {x : ℕ → ℂ} (hi : Function.Injective x)
    (hx : ∀ i, x (i + 1) ∈ turns m n (x i)) : ∃ u, Colored (m.lcm n) x u := by
  have step (i : ℕ) : ∃ q c : ℂ, q ^ m.lcm n = 1 ∧ CyclotomicSize (m.lcm n) 1 c ∧
      x (i + 1) = c + q * (x i - c) := by
    have aux {j : ℕ} {c : ℂ} (ht : Turn m n j c) (h : x (i + 1) ∈ rotOrbit j c (x i)) :
        ∃ q : ℂ, q ^ m.lcm n = 1 ∧ x (i + 1) = c + q * (x i - c) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨Letter.factor j .a ^ k, by rw [pow_right_comm, ht.pow hN, one_pow],
        hk.symm.trans (iterate_rotation ..)⟩
    rcases hx i with h | h
    · have ht : Turn m n m leftCenter := .inl ⟨rfl, rfl⟩
      obtain ⟨q, hq, he⟩ := aux ht h
      exact ⟨q, _, hq, ht.center _, he⟩
    · have ht : Turn m n n rightCenter := .inr ⟨rfl, rfl⟩
      obtain ⟨q, hq, he⟩ := aux ht h
      exact ⟨q, _, hq, ht.center _, he⟩
  choose q c hq hc he using step
  let u : ℕ → ℂ := Nat.rec 1 fun i y ↦ q i * y
  have hu (i : ℕ) : u i ^ m.lcm n = 1 := by
    induction i with
    | zero => exact one_pow _
    | succ i ih => change (q i * u i) ^ m.lcm n = 1; rw [mul_pow, hq, ih, one_mul]
  have hn (i : ℕ) : u i ≠ 0 := by
    intro h
    simpa [h, zero_pow hN] using hu i
  refine ⟨u, hi, hu, fun i j hij h ↦ ?_⟩
  have bound (j : ℕ) (hle : i ≤ j) :
      CyclotomicSize (m.lcm n) (2 * ((j : ℝ) - i)) (x j - (u j / u i) * x i) := by
    induction j, hle using Nat.le_induction with
    | base => simpa [hn i] using CyclotomicSize.zero (m.lcm n)
    | succ j _ ih =>
      have ha := (hc j).add ((CyclotomicSize.of_pow_eq_one hN (hq j)).mul (ih.sub (hc j)))
      rw [he j, show u (j + 1) = q j * u j from rfl]
      convert ha.mono (show 1 + 1 * (2 * ((j : ℝ) - i) + 1) ≤
        2 * ((↑(j + 1) : ℝ) - i) by push_cast; linarith) using 1
      ring
  simpa [← h, hn i] using bound j hij.le

/-- Every member lies in an entire closed orbit of the same seed, possibly
at smaller radii. This includes strict orbits, with no common margin. -/
def Exhausted (m n : ℕ) (r s : ℝ) (p : ℂ) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, ∃ a ≤ r, ∃ b ≤ s, z ∈ orbit m n a b p ∧ orbit m n a b p ⊆ V

private def edge (m n : ℕ) (r s : ℝ) (V : Set ℂ) (x y : ℂ) : Prop :=
  y ∈ V ∧ y ∈ leftDisk r ∩ rightDisk s ∧ y ∈ turns m n x

/-- After the initial block, every vertex is in the closed overlap. -/
theorem Exhausted.ray (h : Exhausted m n r s p V) (hv : V.Infinite) :
    ∃ x : ℕ → ℂ, Function.Injective x ∧ range x ⊆ V ∩ (leftDisk r ∩ rightDisk s) ∧
      ∀ i, x (i + 1) ∈ turns m n (x i) := by
  let R := edge m n r s V
  let T := {y | ReflTransGen R p y}
  have hf (x : ℂ) : {y | R x y}.Finite :=
    ((finite_rotOrbit m leftCenter x).union (finite_rotOrbit n rightCenter x)).subset
      fun _ hy ↦ hy.2.2
  suffices ht : T.Infinite by
    obtain ⟨f, -, hi, he⟩ := SwitchWalk.exists_injective_walk hf ht
    refine ⟨fun i ↦ f (i + 1), fun i j hij ↦ Nat.succ.inj (hi hij), ?_, fun i ↦ (he (i + 1)).2.2⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨(he i).1, (he i).2.1⟩
  intro ht
  let A := ⋃ q ∈ T, rotOrbit m leftCenter q
  let B := ⋃ q ∈ T, rotOrbit n rightCenter q
  have ha : A.Finite := ht.biUnion fun _ _ ↦ finite_rotOrbit _ _ _
  have hb : B.Finite := ht.biUnion fun _ _ ↦ finite_rotOrbit _ _ _
  apply hv
  refine ((ha.union hb).insert p).subset ?_
  intro z hz
  obtain ⟨a, har, b, hbs, ho, hsub⟩ := h z hz
  let S := orbit m n a b p ∩ ({p} ∪ (leftDisk a ∩ A) ∪ (rightDisk b ∩ B))
  have hs : S.Finite := (((finite_singleton p).union
    (ha.inter_of_right _)).union (hb.inter_of_right _)).inter_of_right _
  have hor : orbit m n a b p ⊆ S := by
    refine orbit_subset ⟨mem_orbit_self .., .inl (.inl rfl)⟩ ?_ ?_
    · apply diskPerm_mem_preserving_of_finite hs
      rintro x ⟨hx, hx'⟩ hxl
      have hxa : x ∈ A := by
        rcases hx' with (rfl | h) | h
        · exact mem_iUnion₂.mpr ⟨_, ReflTransGen.refl, mem_rotOrbit_self ..⟩
        · exact h.2
        obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp h.2
        have he : R q x := ⟨hsub hx, ⟨closedBall_subset_closedBall har hxl,
          closedBall_subset_closedBall hbs h.1⟩, .inr hxq⟩
        exact mem_iUnion₂.mpr ⟨x, ReflTransGen.tail hq he, mem_rotOrbit_self ..⟩
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxa
      have hy := apply_mem_orbit (permA_mem_GG m n a b) hx
      rw [permA_apply, genA, diskRotation_of_mem hxl] at hy
      exact ⟨hy, .inl (.inr ⟨mem_closedBall.mpr ((dist_rotation _ _ _).trans_le hxl),
        mem_iUnion₂.mpr ⟨q, hq, rotation_mem_rotOrbit hxq⟩⟩)⟩
    · apply diskPerm_mem_preserving_of_finite hs
      rintro x ⟨hx, hx'⟩ hxr
      have hxb : x ∈ B := by
        rcases hx' with (rfl | h) | h
        · exact mem_iUnion₂.mpr ⟨_, ReflTransGen.refl, mem_rotOrbit_self ..⟩
        · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp h.2
          have he : R q x := ⟨hsub hx, ⟨closedBall_subset_closedBall har h.1,
            closedBall_subset_closedBall hbs hxr⟩, .inl hxq⟩
          exact mem_iUnion₂.mpr ⟨x, ReflTransGen.tail hq he, mem_rotOrbit_self ..⟩
        exact h.2
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxb
      have hy := apply_mem_orbit (permB_mem_GG m n a b) hx
      rw [permB_apply, genB, diskRotation_of_mem hxr] at hy
      exact ⟨hy, .inr ⟨mem_closedBall.mpr ((dist_rotation _ _ _).trans_le hxr),
        mem_iUnion₂.mpr ⟨q, hq, rotation_mem_rotOrbit hxq⟩⟩⟩
  rcases (hor ho).2 with (he | he) | he
  · exact .inl he
  · exact .inr (.inl he.2)
  · exact .inr (.inr he.2)

theorem Exhausted.subset (h : Exhausted m n r s p V) : V ⊆ orbit m n r s p := by
  intro z hz
  obtain ⟨_, ha, _, hb, ho, -⟩ := h z hz
  exact orbit_mono _ _ ha hb _ ho

theorem degree (hN : m.lcm n ≠ 0) (hp : (orbit m n r s p).Infinite) :
    3 ≤ m.lcm n ∧ 1 < (m.lcm n).totient / 2 := by
  have h : m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ) :=
    fun hh ↦ not_finite_iff_infinite.mpr (infinite_GG_of_infinite_orbit hp) (finite_GG hh r s)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  refine ⟨by omega, ?_⟩
  by_cases he : m.lcm n = 7 ∨ m.lcm n = 9 ∨ m.lcm n = 11 ∨ 13 ≤ m.lcm n
  · have := four_lt_totient_iff.mpr he
    omega
  have : m.lcm n = 5 ∨ m.lcm n = 8 ∨ m.lcm n = 10 ∨ m.lcm n = 12 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- A lower bound in the open overlap, even after deleting countably many circles. -/
theorem Exhausted.hausdorff {ι : Type*} [Countable ι] (h : Exhausted m n r s p V)
    (hN : m.lcm n ≠ 0) (hv : V.Infinite) (c : ι → ℂ) (t : ι → ℝ) :
    ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ))) ≤ μH[exponent (m.lcm n)]
      ((closure V ∩ (ball leftCenter r ∩ ball rightCenter s)) \ ⋃ i, sphere (c i) (t i)) := by
  obtain ⟨x, hi, hx, he⟩ := h.ray hv
  obtain ⟨u, hu⟩ := exists_colored hN hi he
  obtain ⟨hn, hd⟩ := degree hN (hv.mono h.subset)
  let K := closure V ∩ (leftDisk r ∩ rightDisk s)
  have hk : IsCompact K := ((isCompact_closedBall _ _).inter_right
    isClosed_closedBall).inter_left isClosed_closure
  have hsub : range x ⊆ K := hx.trans (inter_subset_inter subset_closure Subset.rfl)
  let centers := Sum.elim c (fun b : Bool ↦ if b then leftCenter else rightCenter)
  let radii := Sum.elim t (fun b : Bool ↦ if b then r else s)
  refine (hu.hausdorff hn hd hk hsub centers radii).trans (measure_mono ?_)
  rintro z ⟨⟨hz, hl, hr⟩, hne⟩
  refine ⟨⟨hz, mem_ball.mpr ((mem_closedBall.mp hl).lt_of_ne ?_),
    mem_ball.mpr ((mem_closedBall.mp hr).lt_of_ne ?_)⟩, ?_⟩
  · exact fun e ↦ hne (mem_iUnion.mpr ⟨.inr true, mem_sphere.mpr e⟩)
  · exact fun e ↦ hne (mem_iUnion.mpr ⟨.inr false, mem_sphere.mpr e⟩)
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hne (mem_iUnion.mpr ⟨.inl i, hi⟩)

/-- Independently strict tests at the two disks. Every finite path can
be replayed with some smaller closed radius at each disk. -/
def openOrbit (m n : ℕ) (r s : ℝ) (p : ℂ) : Set ℂ :=
  {z | ∃ a < r, ∃ b < s, z ∈ orbit m n a b p}

theorem openOrbit_eq (n : ℕ) (r : ℝ) (p : ℂ) :
    openOrbit n n r r p = strictOrbit n r p := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, hz⟩
    exact ⟨max a b, max_lt ha hb, orbit_mono _ _ (le_max_left ..) (le_max_right ..) _ hz⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨a, ha, a, ha, hz⟩

theorem exhausted_openOrbit (m n : ℕ) (r s : ℝ) (p : ℂ) :
    Exhausted m n r s p (openOrbit m n r s p) := by
  rintro z ⟨a, ha, b, hb, hz⟩
  exact ⟨a, ha.le, b, hb.le, hz, fun _ hy ↦ ⟨a, ha, b, hb, hy⟩⟩

theorem exhausted_orbit (m n : ℕ) (r s : ℝ) (p : ℂ) :
    Exhausted m n r s p (orbit m n r s p) :=
  fun _ hz ↦ ⟨_, le_rfl, _, le_rfl, hz, Subset.rfl⟩

/-- The dimension estimate applies to the part of the closure strictly inside both disks. -/
theorem Exhausted.dimension (h : Exhausted m n r s p V) (hN : m.lcm n ≠ 0) (hv : V.Infinite) :
    ENNReal.ofReal (exponent (m.lcm n)) ≤
      dimH (closure V ∩ (ball leftCenter r ∩ ball rightCenter s)) := by
  have hd := exponent_pos (degree hN (hv.mono h.subset)).2
  rw [ENNReal.ofReal_eq_coe_nnreal hd.le]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  exact ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le
    ((h.hausdorff hN hv (fun _ : Empty ↦ 0) (fun _ ↦ 0)).trans (measure_mono sdiff_subset))).ne'

end TDCSG.CriticalRadius.OrbitDimension

end
