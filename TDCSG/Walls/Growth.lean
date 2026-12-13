/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorCuts
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Growth of exposed exterior arcs

For order at least two and radius `r > 0`, a strict centre norm record of increment
`δ` gives an injective open arc of jumps of length `2 * min δ r` immediately after
the test. A finite word reaching norm `M` gives disjoint arcs on distinct circles
of total length at least `2 * min 1 (r / 2) * (M - 1)`. Consequently unbounded
programmed walks admit arbitrarily large finite totals. No persistence under
further letters is required.

The same estimates apply to records of any real score increasing by at most the
distance travelled and attaining its maximal possible gain on each test circle.
-/

@[expose] public section

open Set Metric MeasureTheory

namespace TDCSG.Exterior

noncomputable section

variable {n : ℕ} {r : ℝ} {w : List Letter} {l : Letter} {c : ℂ}

/-- Chord displacement is bounded by radius times angular displacement. -/
theorem chord_le (hr : 0 < r) (c : ℂ) (t a : ℝ) :
    dist (circleMap c r t) (circleMap c r a) ≤ r * |t - a| := by
  have he : circleMap c r t - circleMap c r a =
      circleMap 0 r a * (Complex.exp (Complex.I * (↑(t - a) : ℂ)) - 1) := by
    rw [mul_sub, circleMap_zero, mul_one, mul_assoc, ← Complex.exp_add,
      show (a : ℂ) * Complex.I + Complex.I * ↑(t - a) = t * Complex.I by
        push_cast
        ring]
    simp [circleMap]
  rw [dist_eq_norm, he, norm_mul, norm_circleMap_zero, abs_of_pos hr, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le hr.le

/-- A record direction. The norm and signed projections along unit vectors qualify. -/
structure RecordScore (f : ℂ → ℝ) : Prop where
  bound : ∀ x y, f x - f y ≤ dist x y
  initial : ∀ i : Letter, f i.center ≤ 1
  reach : ∀ c : ℂ, ∀ r : ℝ, 0 < r → ∃ x, dist x c = r ∧ f x = f c + r

/-- An arc strictly beyond level `B + r`, observed at a specified test. Its length
is the integral of speed over a nonempty angular interval without repetitions. -/
def JumpArc (n : ℕ) (r : ℝ) (f : ℂ → ℝ) (B : ℝ) (w : List Letter) (l : Letter)
    (L : ℝ) : Prop :=
  let p := pull n w l
  ∃ a b : ℝ, a < b ∧ InjOn (circleMap p r) (Ioo a b) ∧
    (∫ t in Ioo a b, ‖deriv (circleMap p r) t‖) = L ∧
    ∀ t ∈ Ioo a b, let x := circleMap p r t
      B + r < f x ∧ f x ≤ f p + r ∧ dist x p = r ∧ Active n r w x ∧
        ¬ ContinuousAt (run n r (w ++ [l])) x

variable {f : ℂ → ℝ} {B : ℝ}

/-- A record of increment `δ` clears an open arc of length `2 * min δ r`. -/
theorem record_jump_arc (hn : 1 < n) (hr : 0 < r) (hf : RecordScore f)
    (hw : ∀ d ∈ walls n w, f d ≤ B) (hp : B < f (pull n w l)) :
    JumpArc n r f B w l (2 * min (f (pull n w l) - B) r) := by
  let p := pull n w l
  let δ := min (f p - B) r
  have hδ : 0 < δ := lt_min (sub_pos.mpr hp) hr
  let e := δ / r
  have he : 0 < e := div_pos hδ hr
  have he' : e ≤ 1 := (div_le_one hr).mpr (min_le_right ..)
  obtain ⟨x, hx, hx'⟩ := hf.reach p r hr
  let a := (x - p).arg
  have ha : circleMap p r a = x := by
    rw [dist_eq_norm] at hx
    rw [circleMap, ← hx, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  refine ⟨a - e, a + e, by linarith, ?_, ?_, ?_⟩
  · exact (injOn_circleMap_of_abs_sub_le' hr.ne' (by linarith [Real.two_le_pi])).mono
      Ioo_subset_Ico_self
  · simp only [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
      abs_of_pos hr, setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith :
        0 ≤ a + e - (a - e)), smul_eq_mul]
    change (a + e - (a - e)) * r = 2 * δ
    rw [show a + e - (a - e) = 2 * e by ring, mul_assoc, div_mul_cancel₀ δ hr.ne']
  · rintro t ⟨ht, ht'⟩
    let y := circleMap p r t
    have hy : dist y p = r := mem_sphere.mp (circleMap_mem_sphere p hr.le t)
    have hxy : dist x y < f p - B := by
      rw [dist_comm, ← ha]
      exact (chord_le hr p t a).trans_lt (lt_of_lt_of_le
        ((mul_comm _ _).trans_lt ((lt_div_iff₀ hr).mp
          (show |t - a| < e by rw [abs_lt]; constructor <;> linarith))) (min_le_left ..))
    have hlow : B + r < f y := by linarith [hf.bound x y]
    have hact : Active n r w y := active_iff.mpr fun d hd ↦ by
      linarith [hf.bound y d, hw d hd]
    exact ⟨hlow, by linarith [hf.bound y p], hy, hact, discontinuous_snoc hn hr hact hy⟩

private theorem letter_norm (i : Letter) : ‖i.center‖ = 1 := by
  cases i <;> simp [Letter.center, leftCenter, rightCenter]

/-- The radial score exposes the outward part of each record circle. -/
theorem norm_score : RecordScore (‖·‖) where
  bound x y := by rw [dist_eq_norm]; exact norm_sub_norm_le x y
  initial i := (letter_norm i).le
  reach c r hr := by
    by_cases hc : c = 0
    · exact ⟨r, by simp [hc, abs_of_pos hr], by simp [hc, abs_of_pos hr]⟩
    have hp := norm_pos_iff.mpr hc
    let s := r / ‖c‖
    have hs : 0 < s := div_pos hr hp
    have he : s * ‖c‖ = r := div_mul_cancel₀ _ hp.ne'
    refine ⟨(1 + s) • c, ?_, ?_⟩
    · rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.le, he]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, he]

/-- Projection onto a unit direction gives arcs beyond all earlier supporting lines. -/
theorem projection_score {u : ℂ} (hu : ‖u‖ = 1) :
    RecordScore (fun z ↦ (z * star u).re) where
  bound x y := by
    rw [← Complex.sub_re, ← sub_mul, dist_eq_norm]
    simpa [hu] using Complex.re_le_norm ((x - y) * star u)
  initial i := by simpa [hu, letter_norm] using Complex.re_le_norm (i.center * star u)
  reach c r hr := by
    refine ⟨c + r * u, ?_, ?_⟩
    · simp [dist_eq_norm, hu, abs_of_pos hr]
    · change ((c + r * u) * (starRingEnd ℂ) u).re = _
      rw [add_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      simp

/-- Consecutive tests are at distance at most two, even for inverse letters. -/
theorem dist_pull_snoc (n : ℕ) (w : List Letter) (l m : Letter) :
    dist (pull n (w ++ [l]) m) (pull n w l) ≤ 2 := by
  have h : (Family.inverseLetter l).center = l.center := by cases l <;> rfl
  have hfix : globalWord n [Family.inverseLetter l] l.center = l.center := by
    simp [globalWord, Letter.glob, h]
  unfold pull
  rw [List.reverse_append, List.map_append, Family.globalWord_append,
    (isometry_global n _).dist_eq]
  change dist (globalWord n [Family.inverseLetter l] m.center) l.center ≤ 2
  calc
    _ = dist m.center l.center := by
      simpa only [hfix] using (isometry_global n [Family.inverseLetter l]).dist_eq
        m.center l.center
    _ ≤ 2 := by
      rw [dist_eq_norm]
      simpa [letter_norm, one_add_one_eq_two] using norm_sub_le m.center l.center

/-- A centre and the score of the preceding record, with baseline one. -/
structure Exposure where
  center : ℂ
  base : ℝ

/-- The length of the certified part of a record circle. -/
def Exposure.length (f : ℂ → ℝ) (r : ℝ) (a : Exposure) : ℝ :=
  2 * min (f a.center - a.base) r

/-- The band containing an arc, open at its lower edge. -/
def Exposure.band (f : ℂ → ℝ) (r : ℝ) (a : Exposure) : Set ℂ :=
  {x | a.base + r < f x ∧ f x ≤ f a.center + r}

/-- Records in decreasing score order. Each entry witnesses an actual prefix jump. -/
structure Certified (n : ℕ) (r : ℝ) (f : ℂ → ℝ) (w : List Letter)
    (s : List Exposure) : Prop where
  separated : s.Pairwise fun a b ↦ f b.center ≤ a.base
  strict : ∀ a ∈ s, a.base < f a.center
  witness : ∀ a ∈ s, ∃ u i v, w = u ++ i :: v ∧ pull n u i = a.center ∧
    JumpArc n r f a.base u i (a.length f r)

variable {s : List Exposure}

theorem Certified.distinct (hs : Certified n r f w s) : (s.map Exposure.center).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact hs.separated.imp_of_mem fun a _ hab he ↦
    (hs.strict _ a).not_ge (by rwa [he])

theorem Certified.disjoint (hs : Certified n r f w s) :
    s.Pairwise fun a b ↦ Disjoint (a.band f r) (b.band f r) := by
  apply hs.separated.imp
  intro a b hab
  exact Set.disjoint_left.mpr fun x hx hy ↦
    hx.1.not_ge (hy.2.trans (add_le_add_left hab r))

theorem Certified.snoc (hs : Certified n r f w s) (l : Letter) :
    Certified n r f (w ++ [l]) s := by
  refine ⟨hs.separated, hs.strict, fun a ha ↦ ?_⟩
  obtain ⟨u, i, v, rfl, hi⟩ := hs.witness a ha
  exact ⟨u, i, v ++ [l], by simp, hi⟩

private theorem pull_score_le (hf : RecordScore f) (hB : 1 ≤ B)
    (hw : ∀ d ∈ walls n w, f d ≤ B) (l : Letter) : f (pull n w l) - B ≤ 2 := by
  cases w using List.reverseRecOn with
  | nil =>
    change f l.center - B ≤ 2
    linarith [hf.initial l]
  | append_singleton w i =>
    have hi := hw (pull n w i) (by rw [walls_snoc]; exact mem_insert ..)
    linarith [hf.bound (pull n (w ++ [i]) l) (pull n w i), dist_pull_snoc n w i l]

private theorem record_cost (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 2) :
    2 * min 1 (r / 2) * δ ≤ 2 * min δ r := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num)
  · simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (r / 2)) hδ.le
  · have hhalf : 0 ≤ r / 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) hδ.le).trans
      ((mul_le_mul_of_nonneg_left h hhalf).trans_eq (div_mul_cancel₀ r two_ne_zero))

/-- Total arc length certified by these entries. -/
def totalLength (f : ℂ → ℝ) (r : ℝ) (s : List Exposure) : ℝ :=
  (s.map (Exposure.length f r)).sum

/-- A word admits disjoint jump arcs paying for every increase of its running
maximum above one. The bound applies simultaneously to all centres of the word. -/
theorem exposure_growth (hn : 1 < n) (hr : 0 < r) (hf : RecordScore f) (w : List Letter) :
    ∃ s, Certified n r f w s ∧ ∃ B : ℝ, 1 ≤ B ∧ (∀ d ∈ walls n w, f d ≤ B) ∧
      2 * min 1 (r / 2) * (B - 1) ≤ totalLength f r s := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[], ⟨by simp, by simp, by simp⟩, 1, le_rfl, by simp, by simp [totalLength]⟩
  | append_singleton w i ih =>
    obtain ⟨s, hs, B, hB, hw, ht⟩ := ih
    let p := pull n w i
    rcases le_or_gt (f p) B with hp | hp
    · refine ⟨s, hs.snoc i, B, hB, ?_, ht⟩
      rw [walls_snoc, forall_mem_insert]
      exact ⟨hp, hw⟩
    let a : Exposure := ⟨p, B⟩
    refine ⟨a :: s, ⟨?_, ?_, ?_⟩, f p, hB.trans hp.le, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hs.separated⟩
      obtain ⟨u, j, v, he, hj, -⟩ := hs.witness b hb
      exact hw _ ⟨u, j, v, he, hj⟩
    · exact List.forall_mem_cons.mpr ⟨hp, hs.strict⟩
    · exact List.forall_mem_cons.mpr
        ⟨⟨w, i, [], rfl, rfl, record_jump_arc hn hr hf hw hp⟩, (hs.snoc i).witness⟩
    · rw [walls_snoc, forall_mem_insert]
      exact ⟨le_rfl, fun d hd ↦ (hw d hd).trans hp.le⟩
    · change _ ≤ 2 * min (f p - B) r + totalLength f r s
      rw [show f p - 1 = (f p - B) + (B - 1) by ring, mul_add]
      exact add_le_add (record_cost hr (sub_pos.mpr hp) (pull_score_le hf hB hw i)) ht

/-- Taking the farthest centre gives the lower bound in terms of the maximum norm. -/
theorem radial_growth (hn : 1 < n) (hr : 0 < r) (w : List Letter) :
    ∃ s, Certified n r (‖·‖) w s ∧ (s.map Exposure.center).Nodup ∧
      (s.Pairwise fun a b ↦ Disjoint (a.band (‖·‖) r) (b.band (‖·‖) r)) ∧
      ∀ d ∈ walls n w, 2 * min 1 (r / 2) * (‖d‖ - 1) ≤ totalLength (‖·‖) r s := by
  obtain ⟨s, hs, B, -, hw, ht⟩ := exposure_growth hn hr norm_score w
  exact ⟨s, hs, hs.distinct, hs.disjoint, fun d hd ↦
    (mul_le_mul_of_nonneg_left (sub_le_sub (hw d hd) le_rfl) (by positivity)).trans ht⟩

/-- Unbounded programmed walks give arbitrarily large totals within single finite words. -/
theorem unbounded_exposure (hn : 1 < n) (hr : 0 < r) {p : ℕ → ℂ} {W : ℕ → List Letter}
    (hW : Programs n p W) (hp : ∀ B : ℝ, ∃ k, B < ‖p k‖) (L : ℝ) :
    ∃ k s, Certified n r (‖·‖) (W k) s ∧ L < totalLength (‖·‖) r s := by
  let K := 2 * min 1 (r / 2)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨k, hk⟩ := hp (L / K + 1)
  obtain ⟨v, hv⟩ := hW.test k
  obtain ⟨s, hs, -, -, ht⟩ := radial_growth hn hr (W (k + 1))
  have hm : p k ∈ walls n (W (k + 1)) :=
    ⟨W k, .a, v, by simpa using hv.symm, hW.2.1 k⟩
  refine ⟨k + 1, s, hs, lt_of_lt_of_le ?_ (ht _ hm)⟩
  rw [mul_comm, ← div_lt_iff₀ hK]
  linarith

end

end TDCSG.Exterior

end
