/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SturmianPlacementMixed
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Mechanical chords with finite mixed-word menus

Each visit may use a different signed word. A word with the wrong affine action can
match a branch at only one visit. Density then extends the finite closed cover by
the actual translations to both endpoints of each branch.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian.MixedChord

open Set Metric Physics.SpinMask Walls.MixedSpelling

variable {m n : ℕ} {r a x : ℝ} {W : Finset Word} {c h : ℂ}

/-- The same finite menu supplies an active word for every step of the mechanical record. -/
def Record (m n : ℕ) (r : ℝ) (W : Finset Word) (a x : ℝ) (c h : ℂ) : Prop :=
  ∀ i : ℕ, ∃ u ∈ W, Active m n r u (c + site h a x i) ∧
    point m n u (c + site h a x i) = c + site h a x (i + 1)

/-- The two closed phase intervals are covered by globally translating mixed words
from the same menu. The common endpoint belongs to both branches. -/
def Covers (m n : ℕ) (r : ℝ) (W : Finset Word) (a : ℝ) (c h : ℂ) : Prop :=
  (∀ t ∈ Icc 0 (1 - a), ∃ u ∈ W, (∀ z, point m n u z = z + a • h) ∧
    Active m n r u (c + t • h)) ∧
  (∀ t ∈ Icc (1 - a) 1, ∃ u ∈ W, (∀ z, point m n u z = z + (a - 1) • h) ∧
    Active m n r u (c + t • h))

private theorem exists_point_affine (u : Word) :
    ∃ k d : ℂ, ∀ z, point m n u z = k * z + d := by
  induction u with
  | nil => exact ⟨1, 0, fun z ↦ by simp [point]⟩
  | cons block u ih =>
    obtain ⟨b, j⟩ := block
    obtain ⟨k, d, he⟩ := ih
    let q := root (order m n b) ^ j
    refine ⟨q * k, Physics.SpinMask.center b + q * (d - Physics.SpinMask.center b),
      fun z ↦ ?_⟩
    rw [point, he, rot]
    change _ + q * (k * z + d - _) = _
    ring

private theorem continuous_point (u : Word) : Continuous (point m n u) := by
  obtain ⟨k, d, he⟩ := exists_point_affine (m := m) (n := n) u
  rw [show point m n u = fun z ↦ k * z + d from funext he]
  fun_prop

private theorem isClosed_active_pair (u : Word) :
    IsClosed {p : ℝ × ℂ | Active m n p.1 u p.2} := by
  induction u with
  | nil => exact isClosed_univ
  | cons block u ih =>
    obtain ⟨b, j⟩ := block
    have hc := ((continuous_point (m := m) (n := n) u).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × ℂ → ℂ))).dist
        (continuous_const (y := Physics.SpinMask.center b))
    exact ih.inter (isClosed_le hc continuous_fst)

private theorem isClosed_active (u : Word) : IsClosed {z : ℂ | Active m n r u z} :=
  (isClosed_active_pair u).preimage (continuous_const.prodMk continuous_id)

/-- For a fixed menu, slope and length vector, the feasible radii and bases
form a closed set, including when the covering words change at ties. -/
theorem isClosed_covers (W : Finset Word) (a : ℝ) (h : ℂ) :
    IsClosed {p : ℝ × ℂ | Covers m n p.1 W a p.2 h} := by
  have hclosed (d : ℂ) (t : ℝ) :
      IsClosed {p : ℝ × ℂ | ∃ w ∈ W, (∀ z, point m n w z = z + d) ∧
        Active m n p.1 w (p.2 + t • h)} := by
    let T := {w : W // ∀ z, point m n w.1 z = z + d}
    have he : {p : ℝ × ℂ | ∃ w ∈ W, (∀ z, point m n w z = z + d) ∧
        Active m n p.1 w (p.2 + t • h)} =
        ⋃ w : T, {p : ℝ × ℂ | Active m n p.1 w.1.1 (p.2 + t • h)} := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨w, hw, he, hact⟩
        exact ⟨⟨⟨w, hw⟩, he⟩, hact⟩
      · rintro ⟨w, hw⟩
        exact ⟨w.1.1, w.1.2, w.2, hw⟩
    rw [he]
    have hc : Continuous (fun p : ℝ × ℂ ↦ (p.1, p.2 + t • h)) := by fun_prop
    exact isClosed_iUnion_of_finite fun w ↦ (isClosed_active_pair w.1.1).preimage hc
  have hbranch (S : Set ℝ) (d : ℂ) :
      IsClosed {p : ℝ × ℂ | ∀ t ∈ S, ∃ w ∈ W, (∀ z, point m n w z = z + d) ∧
        Active m n p.1 w (p.2 + t • h)} := by
    simpa only [ofPred_forall] using isClosed_biInter (fun t (_ : t ∈ S) ↦ hclosed d t)
  exact (hbranch _ (a • h)).inter (hbranch _ ((a - 1) • h))

/-- A mixed word agreeing with a translation at two distinct points has that global action. -/
theorem translates_of_two_points {u : Word} {z y d : ℂ} (hzy : z ≠ y)
    (hz : point m n u z = z + d) (hy : point m n u y = y + d) :
    ∀ p, point m n u p = p + d := by
  obtain ⟨k, e, he⟩ := exists_point_affine (m := m) (n := n) u
  rw [he] at hz hy
  have hk : k = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (k - 1) * (z - y) = 0 by linear_combination hz - hy)).resolve_right
      (sub_ne_zero.mpr hzy))
  subst k
  have hde : e = d := by simpa only [one_mul, add_right_inj] using hz
  simp [he, hde]

private theorem phase_mem_closed (ha : Irrational a) {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1)
    (hlu : l < u) {S : Set ℝ} (hc : IsClosed S)
    (hv : ∀ i : ℕ, Int.fract (x + i * a) ∈ Ioo l u → Int.fract (x + i * a) ∈ S) :
    Icc l u ⊆ S := by
  rw [← closure_Ioo hlu.ne]
  refine closure_minimal ?_ hc
  intro t ht
  by_contra h
  have hd : DenseRange (fun i : ℕ ↦ i • (a : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using ha
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  let U := (fun s : ℝ ↦ x + s) ⁻¹' (Ioo l u ∩ Sᶜ)
  have hop : IsOpen U :=
    (isOpen_Ioo.inter hc.isOpen_compl).preimage (continuous_const.add continuous_id)
  have hne : U.Nonempty := ⟨t - x, by simpa [U] using And.intro ht h⟩
  obtain ⟨i, y, ⟨hy, hn⟩, e⟩ := hd.exists_mem_open (ho U hop) (hne.image _)
  change (y : AddCircle (1 : ℝ)) = i • (a : AddCircle (1 : ℝ)) at e
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at e
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := i * a - y)).mp
    (by rw [AddCircle.coe_sub, e, sub_self])
  rw [zsmul_eq_mul, mul_one] at hz
  have he : Int.fract (x + i * a) = x + y := by
    rw [show x + i * a = x + y + z by linarith, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨hl.trans hy.1.le, hy.2.trans_le hu⟩
  apply hn
  change x + y ∈ S
  rw [← he]
  exact hv i (by rw [he]; exact hy)

private theorem covers_branch {l u : ℝ} {d : ℂ} (ha : Irrational a) (hh : h ≠ 0)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u)
    (H : ∀ i : ℕ, Int.fract (x + i * a) ∈ Ioo l u →
      ∃ w ∈ W, Active m n r w (c + site h a x i) ∧
        point m n w (c + site h a x i) = c + site h a x i + d) :
    ∀ t ∈ Icc l u, ∃ w ∈ W, (∀ z, point m n w z = z + d) ∧ Active m n r w (c + t • h) := by
  let T := {w : W // ∀ z, point m n w.1 z = z + d}
  let S := ⋃ w : T, {t : ℝ | Active m n r w.1.1 (c + t • h)}
  have hc : IsClosed S := isClosed_iUnion_of_finite fun w ↦
    (isClosed_active w.1.1).preimage (by fun_prop)
  let B := ⋃ w : {w : W // ¬ ∀ z, point m n w.1 z = z + d},
    {i : ℕ | point m n w.1.1 (c + site h a x i) = c + site h a x i + d}
  have hB : B.Finite := finite_iUnion fun w ↦
    Set.Subsingleton.finite fun i hi j hj ↦ by
      by_contra hij
      exact w.2 (translates_of_two_points
        (fun he ↦ hij (site_injective hh ha x (add_left_cancel he))) hi hj)
  obtain ⟨N, hN⟩ := hB.bddAbove
  have hall := phase_mem_closed (x := x + (N + 1 : ℕ) * a) ha hl hu hlu hc
  have hS : Icc l u ⊆ S := hall fun i hi ↦ by
    have he : x + (N + 1 : ℕ) * a + i * a = x + ↑(N + 1 + i) * a := by push_cast; ring
    rw [he] at hi ⊢
    obtain ⟨w, hw, hv, hp⟩ := H (N + 1 + i) hi
    have hglob : ∀ z, point m n w z = z + d := by
      by_contra hn
      have hb : N + 1 + i ∈ B := mem_iUnion.mpr ⟨⟨⟨w, hw⟩, hn⟩, hp⟩
      exact (Nat.not_succ_le_self N) ((Nat.le_add_right (N + 1) i).trans (hN hb))
    exact mem_iUnion.mpr ⟨⟨⟨w, hw⟩, hglob⟩, hv⟩
  intro t ht
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hS ht)
  exact ⟨w.1.1, w.1.2, w.2, hw⟩

/-- A single mechanical record supplies the full closed covers from the original menu. -/
theorem Record.covers (H : Record m n r W a x c h) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0) : Covers m n r W a c h := by
  have step (i : ℕ) := site_step hp ho h x i
  refine ⟨covers_branch (x := x) ha hh le_rfl (by linarith) (by linarith) ?_,
    covers_branch (x := x) ha hh (by linarith) le_rfl (by linarith) ?_⟩
  · intro i hi
    have hb : bit a x i = false := by
      by_contra he
      exact hi.2.not_ge ((bit_eq_true hp ho x i).mp (Bool.eq_true_of_ne_false he))
    obtain ⟨w, hw, hv, he⟩ := H i
    rw [step, hb] at he
    exact ⟨w, hw, hv, by simpa only [Bool.false_eq_true, ↓reduceIte, add_assoc] using he⟩
  · intro i hi
    have hb := (bit_eq_true hp ho x i).mpr hi.1.le
    obtain ⟨w, hw, hv, he⟩ := H i
    rw [step, hb] at he
    exact ⟨w, hw, hv, by simpa only [↓reduceIte, add_assoc] using he⟩

/-- A closed branch cover realizes the record at every phase. -/
theorem Covers.record (H : Covers m n r W a c h) (hp : 0 < a) (ho : a < 1) (x : ℝ) :
    Record m n r W a x c h := by
  intro i
  have ht := Int.fract_nonneg (x + i * a)
  have hs := Int.fract_lt_one (x + i * a)
  rw [site_step hp ho h x i, ← add_assoc]
  cases hb : bit a x i
  · have hv : Int.fract (x + i * a) ≤ 1 - a := le_of_not_ge fun he ↦ by
      have hb' := (bit_eq_true hp ho x i).mpr he
      simp [hb] at hb'
    obtain ⟨w, hw, hglob, ha⟩ := H.1 _ ⟨ht, hv⟩
    exact ⟨w, hw, ha, hglob _⟩
  · obtain ⟨w, hw, hglob, ha⟩ := H.2 _ ⟨(bit_eq_true hp ho x i).mp hb, hs.le⟩
    exact ⟨w, hw, ha, hglob _⟩

end TDCSG.CriticalRadius.Sturmian.MixedChord
