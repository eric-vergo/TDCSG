/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianRealization
import TDCSG.CriticalRadius.IntervalOrbit
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Exact tests for prescribed mechanical returns

An infinite track follows a translated phase segment. Irrationality forces
the cost at both ends of each branch, even if the track misses the seam.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Continuation

variable {n : ℕ} {a x r : ℝ}

/-- Test each word on its own subsegment. Charge both words at the common endpoint. -/
noncomputable def selectedCost (n : ℕ) (w : Bool → List Letter) (a : ℝ) (c h : ℂ) : ℝ :=
  let m := c + (1 - a) • h
  max (max (wordCost n (w false) c) (wordCost n (w false) m))
    (max (wordCost n (w true) m) (wordCost n (w true) (c + h)))

theorem bit_eq_true (hp : 0 < a) (ho : a < 1) (x : ℝ) (i : ℕ) :
    bit a x i = true ↔ 1 - a ≤ Int.fract (x + i * a) := by
  rw [bit, decide_eq_true_eq, sub_eq_iff_eq_add, add_comm (1 : ℤ),
    show x + ↑(i + 1 : ℕ) * a = x + ↑i * a + a by push_cast; ring,
    ← add_zero ⌊x + ↑i * a⌋, ← Int.floor_eq_zero_iff.mpr ⟨hp.le, ho⟩,
    Int.floor_add_eq_add_add_one_iff, Int.fract_eq_self.mpr ⟨hp.le, ho⟩, sub_le_iff_le_add]

private theorem extend_phase (ha : Irrational a) {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1)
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

private theorem branch_iff (ha : Irrational a) (hr : 0 ≤ r)
    {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) (w : List Letter) (c h : ℂ) :
    (wordCost n w (c + l • h) ≤ r ∧ wordCost n w (c + u • h) ≤ r) ↔
    ∀ i : ℕ, Int.fract (x + i * a) ∈ Ico l u →
      WordValid n r w (c + site h a x i) (c + site h a x i) := by
  constructor
  · rintro ⟨h₁, h₂⟩ i hi
    obtain ⟨s, t, hs, ht, he, e⟩ := Icc_subset_segment (Ico_subset_Icc_self hi)
    have H := convex_wordValid n r w ((wordCost_le_iff hr).mp h₁)
      ((wordCost_le_iff hr).mp h₂) hs ht he
    have ht' : s • (c + l • h) + t • (c + u • h) = c + site h a x i := by
      rw [site, ← e, add_smul, smul_assoc, smul_assoc, smul_add, smul_add,
        add_add_add_comm, ← add_smul, he, one_smul]
    rwa [ht'] at H
  · intro hv
    have H : Icc l u ⊆ {t : ℝ | wordCost n w (c + t • h) ≤ r} :=
      extend_phase ha (x := x) hl hu hlu (isClosed_le
        ((lipschitzWith_wordCost n w).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))) continuous_const)
        (fun i hi ↦ (wordCost_le_iff hr).mpr (hv i (Ioo_subset_Ico_self hi)))
    exact ⟨H (left_mem_Icc.mpr hlu.le), H (right_mem_Icc.mpr hlu.le)⟩

/-- The selected-word budget is sharp for each individual starting phase. -/
theorem selectedCost_le_iff (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (hr : 0 ≤ r)
    (x : ℝ) (w : Bool → List Letter) (c h : ℂ) :
    selectedCost n w a c h ≤ r ↔ ∀ i,
      WordValid n r (w (bit a x i)) (c + site h a x i) (c + site h a x i) := by
  have h₀ := branch_iff (n := n) (x := x) ha hr le_rfl (sub_le_self 1 hp.le)
    (sub_pos.mpr ho) (w false) c h
  have h₁ := branch_iff (n := n) (x := x) ha hr (sub_nonneg.mpr ho.le) le_rfl
    (sub_lt_self 1 hp) (w true) c h
  simp only [zero_smul, add_zero] at h₀
  simp only [one_smul] at h₁
  simp only [selectedCost, max_le_iff, h₀, h₁]
  constructor
  · rintro ⟨hf, ht⟩ i
    cases e : bit a x i
    · exact hf i ⟨Int.fract_nonneg _, lt_of_not_ge (fun h ↦ by
        rw [(bit_eq_true hp ho x i).mpr h] at e; contradiction)⟩
    · exact ht i ⟨(bit_eq_true hp ho x i).mp e, Int.fract_lt_one _⟩
  · intro hv
    constructor
    · intro i hi
      have e := (bit_eq_true hp ho x i).not.mpr hi.2.not_ge
      simpa [Bool.eq_false_iff.mpr e] using hv i
    · intro i hi
      simpa [(bit_eq_true hp ho x i).mpr hi.1] using hv i

private theorem endpoint_bound {p : ℂ} {w : List Letter} (hw : WordValid n r w p p)
    (hne : w ≠ []) : ‖globalWord n w p‖ ≤ r + 1 := by
  have hv := Family.wordValid_reverse_inverse hw
  generalize globalWord n w p = y at *
  have ne : w.reverse.map Family.inverseLetter ≠ [] := by simpa
  generalize w.reverse.map Family.inverseLetter = v at hv ne
  cases v with
  | nil => contradiction
  | cons l v =>
    rw [← dist_zero_right]
    apply (dist_triangle _ l.center _).trans
    have hc : dist l.center 0 = 1 := by
      cases l <;> simp [Letter.center, leftCenter, rightCenter]
    rw [hc]
    exact add_le_add_left (Metric.mem_closedBall.mp hv.1) _

private theorem translate_track (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    {w : Bool → List Letter} {z : ℕ → ℂ} (H : Tracks n r w (bit a x) z) :
    ∃ h : ℂ, h ≠ 0 ∧ ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h := by
  obtain ⟨hv, hs, hi⟩ := H
  have e (i) := (hs i).trans (IntervalWalk.applyWord_eq_globalWord_of_valid (hv i))
  have B (i) : ‖z i‖ ≤ max ‖z 0‖ (r + 1) := by
    induction i with
    | zero => exact le_max_left _ _
    | succ i ih =>
      rw [e]
      by_cases he : w (bit a x i) = []
      · rwa [he, globalWord]
      · exact le_max_of_le_right (endpoint_bound (hv i) he)
  have hw := (word_slope hn ha hp ho w hv hs hi).2
  let v := fun b ↦ globalWord n (w b) 0
  have step (i) : z (i + 1) = (1 : ℂ) * z i + v (bit a x i) := by
    rw [e, hw, one_mul]
  obtain ⟨-, ne, he⟩ := rigidity (u := fun _ ↦ 1) hn (fun _ ↦ one_pow n) ha hp ho step B hi
  have eq := (eq_div_iff (sub_ne_zero.mpr ne)).mp he
  refine ⟨v false - v true, sub_ne_zero.mpr ne, fun b y ↦ ?_⟩
  rw [hw]
  congr 1
  change v b = _
  cases b
  · exact eq.symm
  · simp only [↓reduceIte, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -eq

/-- Exact fixed-word criterion. The only freedom in the starting position
is the base `c` of the phase segment. The words determine its displacement `h`. -/
theorem tracks_iff_selectedCost (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hr : 0 ≤ r) (w : Bool → List Letter) (z : ℕ → ℂ) :
    Tracks n r w (bit a x) z ↔
      ∃ c h : ℂ, h ≠ 0 ∧ (∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) ∧
        selectedCost n w a c h ≤ r ∧ ∀ i, z i = c + site h a x i := by
  constructor
  · intro H
    obtain ⟨h, hh, hw⟩ := translate_track hn ha hp ho H
    let c := z 0 - site h a x 0
    have he (i) : z i = c + site h a x i := by
      induction i with
      | zero => exact (sub_add_cancel _ _).symm
      | succ i ih =>
        rw [H.2.1, IntervalWalk.applyWord_eq_globalWord_of_valid (H.1 i), hw,
          ih, site_step hp ho, add_assoc]
    refine ⟨c, h, hh, hw, (selectedCost_le_iff ha hp ho hr x w c h).mpr (fun i ↦ ?_), he⟩
    rw [← he]
    exact H.1 i
  · rintro ⟨c, h, hh, hw, hc, he⟩
    have hv (i) : WordValid n r (w (bit a x i)) (z i) (z i) := by
      rw [he]
      exact (selectedCost_le_iff ha hp ho hr x w c h).mp hc i
    refine ⟨hv, fun i ↦ ?_, infinite_range_of_injective ?_⟩
    · rw [IntervalWalk.applyWord_eq_globalWord_of_valid (hv i), hw, he, he, site_step hp ho,
        add_assoc]
    · intro i j e
      rw [he, he] at e
      exact site_injective hh ha x (add_left_cancel e)

/-- The same words work from every phase at the same radius, with a matching
change of initial position. -/
theorem Tracks.rephase (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hr : 0 ≤ r) {w : Bool → List Letter} {z : ℕ → ℂ}
    (H : Tracks n r w (bit a x) z) (y : ℝ) : ∃ t, Tracks n r w (bit a y) t := by
  obtain ⟨c, h, hh, hw, hc, -⟩ := (tracks_iff_selectedCost hn ha hp ho hr w z).mp H
  exact ⟨fun i ↦ c + site h a y i, (tracks_iff_selectedCost hn ha hp ho hr w _).mpr
    ⟨c, h, hh, hw, hc, fun _ ↦ rfl⟩⟩

end TDCSG.CriticalRadius.Sturmian
