/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ProjectionHeight
import TDCSG.CriticalRadius.MixedFrameGapRay
import TDCSG.CriticalRadius.OrbitQuotient

/-!
# One repeatable forward block above the first infinite-orbit radius

Take a segment of an injective critical frame ray with the same slope at
both ends. All its tests stay active under small changes of the seed.
-/

@[expose] public section

namespace TDCSG.Physics.HeatRecord

open Complex CriticalRadius CriticalRadius.ProjectionHeight Supercritical Metric

variable {m n : ℕ} {p : ℂ} {R r ε : ℝ}

/-- Every letter is forward and acts strictly inside its disk at the time of the test. -/
def Fires (m n : ℕ) (r : ℝ) : List Letter → ℂ → Prop
  | [], _ => True
  | l :: w, z => (l = .a ∨ l = .b) ∧ dist z l.center < r ∧
      Fires m n r w (l.perm (side m n l) (side r r l) z)

private noncomputable def site (a : ActiveFrameRay m n p R) (i : ℕ) (z : ℂ) : ℂ :=
  (a.frame i).1 * z + (a.frame i).2

private theorem active (a : ActiveFrameRay m n p R) (hN : m.lcm n ≠ 0) (i : ℕ) :
    dist (site a i p) (a.center i) ≤ R := by
  rw [site, dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN),
    dist_comm]
  exact mem_closedBall.mp (a.active i)

private theorem close_return (a : ActiveFrameRay m n p R) (hN : m.lcm n ≠ 0)
    (hε : 0 < ε) : ∃ i j, i < j ∧ (a.frame i).1 = (a.frame j).1 ∧
      dist (site a j p) (site a i p) < ε := by
  have hmem (i : ℕ) : site a i p ∈ closedBall leftCenter R ∪ closedBall rightCenter R := by
    have h := active a hN i
    rcases a.turn i with ⟨_, he⟩ | ⟨_, he⟩
    · exact Or.inl (mem_closedBall.mpr (he ▸ h))
    · exact Or.inr (mem_closedBall.mpr (he ▸ h))
  obtain ⟨_, _, f, hf, ht⟩ :=
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).tendsto_subseq hmem
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  have hm : Set.MapsTo (fun i ↦ (a.frame (f i)).1) (Set.Ici k)
      {u : ℂ | u ^ m.lcm n = 1} := fun i _ ↦ a.pow_eq_one _
  obtain ⟨i, hi, j, hj, hij, he⟩ :=
    (Set.Ici_infinite k).exists_lt_map_eq_of_mapsTo hm (finite_setOf_pow_eq_one hN)
  exact ⟨_, _, hf hij, he, hk j hj i hi⟩

private theorem replay (a : ActiveFrameRay m n p R) (hN : m.lcm n ≠ 0)
    (r : ℝ) (i d : ℕ) : ∃ w : List Letter, ∀ z : ℂ, dist z p < r - R →
      Fires m n r w (site a i z) ∧ word m n r r w (site a i z) = site a (i + d) z := by
  induction d generalizing i with
  | zero => exact ⟨[], fun _ _ ↦ ⟨trivial, rfl⟩⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih (i + 1)
    obtain ⟨l, hl, hside, hc⟩ : ∃ l : Letter, (l = .a ∨ l = .b) ∧
        side m n l = a.order i ∧ l.center = a.center i := by
      rcases a.turn i with ⟨ho, hc⟩ | ⟨ho, hc⟩
      · exact ⟨.a, Or.inl rfl, ho.symm, hc.symm⟩
      · exact ⟨.b, Or.inr rfl, ho.symm, hc.symm⟩
    refine ⟨l :: w, fun z hz ↦ ?_⟩
    have ht : dist (site a i z) l.center < r := by
      rw [hc, site, dist_affine_eq_dist_pullback
        (norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN)]
      have ha := active a hN i
      rw [site, dist_affine_eq_dist_pullback
        (norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN)] at ha
      exact lt_of_le_of_lt (dist_triangle _ p _) (by linarith)
    have step : l.perm (side m n l) (side r r l) (site a i z) = site a (i + 1) z := by
      have hr : side r r l = r := by cases l <;> rfl
      rw [hr, Letter.perm_apply_of_mem (mem_closedBall.mpr ht.le), hside, Letter.glob, hc,
        site, site, a.step]
      have he : Letter.factor (a.order i) l = Letter.factor (a.order i) .a := by
        rcases hl with rfl | rfl <;> rfl
      rw [he]
      dsimp only
      ring
    rw [Fires, word, step, show i + d.succ = i + 1 + d by omega]
    exact ⟨⟨hl, ht, (hw z hz).1⟩, (hw z hz).2⟩

/-- Above the first threshold a whole open ball admits one arbitrarily small nonzero
translation by a common strictly active forward word. -/
theorem translation (ha : Admissible m n) (_hr : firstRadius m n < r) (hε : 0 < ε) :
    ∃ (x v : ℂ) (w : List Letter), v ≠ 0 ∧ ‖v‖ < ε ∧
      ∀ z : ℂ, dist z x < r - firstRadius m n →
        Fires m n r w z ∧ word m n r r w z = z + v := by
  have hN : m.lcm n ≠ 0 := by have := three_le_lcm ha; omega
  obtain ⟨p, ⟨a⟩⟩ := exists_activeFrameRay_firstRadius ha
  obtain ⟨i, j, hij, he, hd⟩ := close_return a hN hε
  obtain ⟨w, hw⟩ := replay a hN r i (j - i)
  rw [Nat.add_sub_of_le hij.le] at hw
  have hn := norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hN
  have hu : (a.frame i).1 ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)
  rw [dist_eq_norm] at hd
  refine ⟨site a i p, site a j p - site a i p, w, sub_ne_zero.mpr ?_, hd, ?_⟩
  · intro h
    simp only [site, he, add_right_inj] at h
    exact hij.ne (a.injective (Prod.ext he h.symm))
  · intro z hz
    let y := p + (z - site a i p) / (a.frame i).1
    have hy : dist y p < r - firstRadius m n := by
      simpa [y, dist_eq_norm, norm_div, hn] using hz
    have heq : site a i y = z := by
      simp only [y, site, mul_add, mul_div_cancel₀ _ hu]
      ring
    have h := hw y hy
    rw [heq] at h
    refine ⟨h.1, h.2.trans ?_⟩
    conv_rhs => lhs; rw [← heq]
    unfold site
    rw [he]
    ring

/-- All block endpoints occur in order along a single trajectory. -/
theorem progression (ha : Admissible m n) (hr : firstRadius m n < r) (hε : 0 < ε)
    (L : ℕ) : ∃ (x v : ℂ) (w : List Letter), v ≠ 0 ∧ ‖v‖ < ε ∧
      ∀ j : ℕ, j ≤ L → (word m n r r w)^[j] x = x + j * v ∧
        Fires m n r w (x + j * v) := by
  obtain ⟨x, v, w, hv, hd, hw⟩ := translation ha hr
    (lt_min hε (div_pos (sub_pos.mpr hr) (by positivity : 0 < (L : ℝ) + 1)))
  obtain ⟨he, hb⟩ := lt_min_iff.mp hd
  have h (j : ℕ) (hj : j ≤ L) := hw (x + j * v) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
    apply lt_of_le_of_lt _ ((lt_div_iff₀' (by positivity)).mp hb)
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans (by linarith)) (norm_nonneg _))
  refine ⟨x, v, w, hv, he, fun j hj ↦ ⟨?_, (h j hj).1⟩⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), (h j (by omega)).2, Nat.cast_succ]
    ring

/-- The same step may depend on the requested length. -/
def HasProgressions (m n : ℕ) (r : ℝ) : Prop :=
  ∀ L : ℕ, ∃ (x v : ℂ) (w : List Letter), v ≠ 0 ∧
    ∀ j : ℕ, j ≤ L → (word m n r r w)^[j] x = x + j * v ∧ Fires m n r w (x + j * v)

/-- Unbounded block lengths force the first threshold, even with varying starting sites. -/
theorem firstRadius_le (ha : Admissible m n) (h : HasProgressions m n r) :
    firstRadius m n ≤ r := by
  apply (hasInfinite_iff_firstRadius_le ha).mp
  apply hasInfinite_closedUnion_iff.mpr
  constructor
  intro hf
  let L := Nat.card (GG m n r r)
  obtain ⟨x, v, w, hv, hw⟩ := h L
  have hm (j : ℕ) : (word m n r r w)^[j] x ∈ orbit m n r r x := by
    induction j with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← orbit_eq_of_mem ih]
      exact word_mem_orbit ..
  have hl : ((L + 1 : ℕ) : ℕ∞) ≤ (orbit m n r r x).encard := by
    apply (Set.le_encard_iff_exists_fin_injective _ _).mpr
    refine ⟨fun i ↦ x + i.val * v, fun i ↦ ?_, fun i j he ↦ ?_⟩
    · dsimp only
      rw [← (hw i.val (by omega)).1]
      exact hm _
    · exact Fin.ext (Nat.cast_injective (R := ℂ)
        (mul_right_cancel₀ hv (add_left_cancel he)))
  have hle : L + 1 ≤ L := by exact_mod_cast hl.trans (encard_orbit_le_card m n r r x)
  omega

/-- A fixed positive radius margin for arbitrary lengths is equivalent to being above
the first threshold. This does not assert attainment without that margin. -/
theorem margin_iff (ha : Admissible m n) :
    (∃ s < r, HasProgressions m n s) ↔ firstRadius m n < r := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact (firstRadius_le ha h).trans_lt hs
  · intro hr
    obtain ⟨s, hs, h⟩ := exists_between hr
    refine ⟨s, h, fun L ↦ ?_⟩
    obtain ⟨x, v, w, hv, -, hw⟩ := progression ha hs zero_lt_one L
    exact ⟨x, v, w, hv, hw⟩

end TDCSG.Physics.HeatRecord
