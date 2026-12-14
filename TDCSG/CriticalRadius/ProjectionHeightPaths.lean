/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightBasic
public import TDCSG.CriticalRadius.ThresholdContacts
public import TDCSG.Supercritical.FirstRadius
import Mathlib.Algebra.Polynomial.Roots

/-!
# Mixed-order paths with shared disk tests

Record a point by its full affine frame. The set of allowed pulled-back tests
can be a disk in seed coordinates or a finite list of centers. Each additional
frame in a rooted exploration needs at most one additional test.
-/

@[expose] public section

open Complex Metric Polynomial Set TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.ProjectionHeight

/-- Order and center of a forward turn of one of the two disks. -/
def Turn (m n j : ℕ) (c : ℂ) : Prop :=
  (j = m ∧ c = leftCenter) ∨ (j = n ∧ c = rightCenter)

/-- A path of length `i` to a frame, using only tests from `A`. -/
inductive Path (m n : ℕ) (A : Set ℂ) : ℕ → ℂ × ℂ → Prop
  | one : Path m n A 0 (1, 0)
  | step {i j : ℕ} {u b c : ℂ} (h : Path m n A i (u, b)) (ht : Turn m n j c)
      (ha : (c - b) / u ∈ A) :
      Path m n A (i + 1) (Letter.factor j .a * u, c + Letter.factor j .a * (b - c))

/-- Frames obtained by paths of arbitrary finite length using tests from `A`. -/
def frames (m n : ℕ) (A : Set ℂ) : Set (ℂ × ℂ) := {f | ∃ i, Path m n A i f}

variable {m n i j k : ℕ} {x c : ℂ} {r : ℝ} {A B : Set ℂ} {f : ℂ × ℂ}

theorem Turn.center (h : Turn m n j c) (N : ℕ) : CyclotomicSize N 1 c := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (CyclotomicSize.one N).neg
  · exact CyclotomicSize.one N

theorem Turn.pow (h : Turn m n j c) (hN : m.lcm n ≠ 0) :
    Letter.factor j .a ^ (m.lcm n) = 1 := by
  have hd : j ∣ m.lcm n := by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  exact ((isPrimitiveRoot_factor (ne_zero_of_dvd_ne_zero hN hd)).pow_eq_one_iff_dvd _).mpr hd

theorem Path.mono (h : Path m n A i f) (hab : A ⊆ B) : Path m n B i f := by
  induction h with
  | one => exact .one
  | step _ ht ha ih => exact .step ih ht (hab ha)

theorem frames_mono (hab : A ⊆ B) : frames m n A ⊆ frames m n B := by
  rintro f ⟨i, hi⟩
  exact ⟨i, hi.mono hab⟩

theorem Path.bounds (h : Path m n A i f) (hN : m.lcm n ≠ 0) :
    f.1 ^ (m.lcm n) = 1 ∧ CyclotomicSize (m.lcm n) (2 * i) f.2 := by
  induction h with
  | one => exact ⟨one_pow _, by simpa using CyclotomicSize.zero (m.lcm n)⟩
  | @step i j u b c _ ht _ ih =>
    have hq := CyclotomicSize.of_pow_eq_one hN (ht.pow hN)
    have hc := ht.center (m.lcm n)
    exact ⟨by dsimp; rw [mul_pow, ht.pow hN, ih.1, one_mul],
      (hc.add (hq.mul (ih.2.sub hc))).mono (by push_cast; linarith)⟩

theorem Path.test_size {u b : ℂ} (h : Path m n A i (u, b)) (hN : m.lcm n ≠ 0)
    (ht : Turn m n j c) : CyclotomicSize (m.lcm n) (2 * i + 1) ((c - b) / u) := by
  obtain ⟨hu, hb⟩ := h.bounds hN
  rw [div_eq_mul_inv]
  have hi : u⁻¹ ^ (m.lcm n) = 1 := by rw [inv_pow, hu, inv_one]
  exact (((ht.center _).sub hb).mul (.of_pow_eq_one hN hi)).mono (by linarith)

private theorem step_eval {u b : ℂ} (h : u * x + b ∈ closedBall c r) :
    (Letter.factor j .a * u) * x + (c + Letter.factor j .a * (b - c)) =
      diskPerm j c r (u * x + b) := by
  rw [diskPerm_apply, diskRotation_of_mem h]
  simp only [rotation, Letter.factor]
  ring

/-- Enclosing all the tests makes each step an actual disk move. -/
theorem Path.eval_mem_orbit (h : Path m n A i f) (hN : m.lcm n ≠ 0)
    (ha : A ⊆ closedBall x r) : f.1 * x + f.2 ∈ orbit m n r r x := by
  induction h with
  | one => simpa using mem_orbit_self m n r r x
  | @step i j u b c h ht htest ih =>
    have hmem : u * x + b ∈ closedBall c r := by
      rw [mem_closedBall, dist_affine_eq_dist_pullback
        (norm_eq_one_of_pow_eq_one (h.bounds hN).1 hN), dist_comm]
      exact mem_closedBall.1 (ha htest)
    dsimp only
    rw [step_eval hmem]
    apply apply_mem_orbit _ ih
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact permA_mem_GG _ _ _ _
    · exact permB_mem_GG _ _ _ _

theorem image_frames_eq_orbit (hN : m.lcm n ≠ 0) (x : ℂ) (r : ℝ) :
    (fun f : ℂ × ℂ ↦ f.1 * x + f.2) '' frames m n (closedBall x r) = orbit m n r r x := by
  let S := (fun f : ℂ × ℂ ↦ f.1 * x + f.2) '' frames m n (closedBall x r)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨f, ⟨i, hi⟩, rfl⟩
    exact hi.eval_mem_orbit hN Subset.rfl
  have hmaps {j : ℕ} {c : ℂ} (ht : Turn m n j c) : MapsTo (diskPerm j c r) S S := by
    rintro _ ⟨⟨u, b⟩, ⟨i, hi⟩, rfl⟩
    by_cases h : u * x + b ∈ closedBall c r
    · have ha : (c - b) / u ∈ closedBall x r := by
        rw [mem_closedBall, dist_comm, ← dist_affine_eq_dist_pullback
          (norm_eq_one_of_pow_eq_one (hi.bounds hN).1 hN)]
        exact mem_closedBall.1 h
      exact ⟨_, ⟨i + 1, hi.step ht ha⟩, step_eval h⟩
    · change diskPerm j c r (u * x + b) ∈ S
      rw [diskPerm_apply, diskRotation_of_notMem h]
      exact ⟨(u, b), ⟨i, hi⟩, rfl⟩
  have hm := ne_zero_of_dvd_ne_zero hN (Nat.dvd_lcm_left _ _)
  have hn := ne_zero_of_dvd_ne_zero hN (Nat.dvd_lcm_right _ _)
  exact orbit_subset (S := S) ⟨(1, 0), ⟨0, .one⟩, by simp⟩
    (mem_preserving_of_mapsTo hm (iterate_genA_self hm r) (hmaps (.inl ⟨rfl, rfl⟩)))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (.inr ⟨rfl, rfl⟩)))

theorem encard_frames_le_card (hN : m.lcm n ≠ 0) [Finite (GG m n r r)] (x : ℂ) :
    (frames m n (closedBall x r)).encard ≤
      (nthRootsFinset (m.lcm n) (1 : ℂ)).card * Nat.card (GG m n r r) := by
  let S := (nthRootsFinset (m.lcm n) (1 : ℂ) : Set ℂ) ×ˢ orbit m n r r x
  let e : ℂ × ℂ → ℂ × ℂ := fun f ↦ (f.1, f.1 * x + f.2)
  refine le_trans (b := S.encard) (encard_le_encard_of_injOn (f := e) ?_ ?_) ?_
  · rintro f ⟨i, hi⟩
    exact ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).2 (hi.bounds hN).1,
      hi.eval_mem_orbit hN Subset.rfl⟩
  · rintro ⟨u, b⟩ _ ⟨v, d⟩ _ he
    have hu : u = v := congrArg Prod.fst he
    have hb : u * x + b = v * x + d := congrArg Prod.snd he
    subst v
    exact Prod.ext rfl (add_left_cancel hb)
  · rw [encard_prod, encard_coe_eq_coe_finsetCard]
    gcongr
    exact encard_orbit_le_card m n r r x

private theorem exit {F : Finset (ℂ × ℂ)} (hroot : (1, 0) ∈ F)
    (h : Path m n A i f) (hout : f ∉ F) :
    ∃ (u b c : ℂ) (j : ℕ), (u, b) ∈ F ∧ Turn m n j c ∧ (c - b) / u ∈ A ∧
      (Letter.factor j .a * u, c + Letter.factor j .a * (b - c)) ∉ F := by
  induction h with
  | one => contradiction
  | @step i j u b c _ ht ha ih =>
    by_cases h : (u, b) ∈ F
    · exact ⟨u, b, c, j, h, ht, ha, hout⟩
    · exact ih h

/-- Grow a connected family by the first edge leaving it. The short stored path
to the predecessor replaces the possibly long original prefix. -/
theorem short_support (hN : m.lcm n ≠ 0) (k : ℕ)
    (h : ((k + 1 : ℕ) : ℕ∞) ≤ (frames m n A).encard) :
    ∃ (F : Finset (ℂ × ℂ)) (B : Finset ℂ), (1, 0) ∈ F ∧ F.card = k + 1 ∧
      B.card ≤ k ∧ (B : Set ℂ) ⊆ A ∧ (∀ a ∈ B, CyclotomicSize (m.lcm n) (2 * k - 1) a) ∧
      ∀ f ∈ F, ∃ i ≤ k, Path m n B i f := by
  classical
  induction k with
  | zero =>
    refine ⟨{(1, 0)}, ∅, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact ⟨0, le_rfl, .one⟩
  | succ k ih =>
    have hlt := (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self (k + 1))).trans_le h
    obtain ⟨F, B, hroot, hF, hB, hsub, hsize, hpaths⟩ := ih hlt.le
    have hnot : ¬frames m n A ⊆ (F : Set (ℂ × ℂ)) := by
      intro hsub'
      apply hlt.not_ge
      simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard hsub'
    obtain ⟨f, ⟨i, hi⟩, hout⟩ := not_subset.1 hnot
    obtain ⟨u, b, c, j, hprev, ht, ha, hnew⟩ := exit hroot hi hout
    obtain ⟨l, hl, hpath⟩ := hpaths _ hprev
    let a := (c - b) / u
    let g := (Letter.factor j .a * u, c + Letter.factor j .a * (b - c))
    have hinc : (B : Set ℂ) ⊆ ↑(insert a B : Finset ℂ) :=
      fun _ hx ↦ Finset.mem_insert_of_mem hx
    refine ⟨insert g F, insert a B, Finset.mem_insert_of_mem hroot,
      by rw [Finset.card_insert_of_notMem hnew, hF],
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hB),
      by simpa only [Finset.coe_insert, insert_subset_iff] using And.intro ha hsub, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hpath.test_size hN ht).mono (by
          push_cast; linarith [show (l : ℝ) ≤ k by exact_mod_cast hl])
      · exact (hsize x hx).mono (by push_cast; linarith)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨l + 1, Nat.succ_le_succ hl, .step (hpath.mono hinc) ht (Finset.mem_insert_self _ _)⟩
      obtain ⟨t, hle, hp⟩ := hpaths _ hx
      exact ⟨t, Nat.le_succ_of_le hle, hp.mono hinc⟩

end TDCSG.CriticalRadius.ProjectionHeight

end
