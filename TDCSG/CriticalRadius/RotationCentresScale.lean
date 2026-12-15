/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RotationCentres
import TDCSG.CriticalRadius.ChordCopy
import TDCSG.CriticalRadius.PositiveReturns
import TDCSG.Supercritical.SevenOrigin
import TDCSG.Family.RepeatWord

/-!
# Transport of rotations through a scaled disk model

A disk group element may have idle letters, even if its local action agrees
with an affine map. A recurrent active subword recovers both the endpoint
and the linear factor at a point of agreement on an open neighborhood.
This transports exact centres through every iteration of a scaled copy.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.RotationCentres

open Set Filter Metric Equiv Family Continuation Supercritical
open scoped Topology

variable {n : ℕ} {g : Perm ℂ} {p q C u : ℂ} {r R s : ℝ}

/-- Local affine agreement of a physical disk motion yields an active word
with that exact affine formula at the centre of the neighborhood. -/
theorem frame_of_local (hn : n ≠ 0) (hr : 0 ≤ r) (hg : g ∈ GG n n r r)
    (h : ∀ᶠ z in 𝓝 p, g z = u * (z - p) + q) : q ∈ frameEndpoints n r p u := by
  obtain ⟨w, hw⟩ := exists_applyWord_eq hg
  have hsub : ∃ᶠ z in 𝓝[≠] p, ∃ v ∈ {v | v ∈ w.sublists},
      WordValid n r v z z ∧ globalWord n v z = u * (z - p) + q := by
    apply Eventually.frequently
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
    obtain ⟨v, hv, hv', he⟩ := IntervalWalk.exists_active_sublist n r w z
    exact ⟨v, List.mem_sublists.mpr hv, hv', he.trans ((hw z).trans hz)⟩
  obtain ⟨v, -, hv⟩ := (frequently_exists_finite w.sublists.finite_toSet).mp hsub
  have ht : Tendsto id (𝓝[≠] p) (𝓝 p) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : IsClosed {z | wordCost n v z ≤ r} :=
    isClosed_le (lipschitzWith_wordCost n v).continuous continuous_const
  have hvalid : WordValid n r v p p := (wordCost_le_iff hr).mp
    (hc.mem_of_frequently_of_tendsto (hv.mono fun _ hz ↦ (wordCost_le_iff hr).mpr hz.1) ht)
  obtain ⟨a, b, -, ha⟩ := exists_reachableFrame_of_wordValid hn hvalid
  have he : ∃ᶠ z in 𝓝[≠] p, a * z + b = u * (z - p) + q :=
    hv.mono fun z hz ↦ (ha z).symm.trans hz.2
  have hclosed : IsClosed {z : ℂ | a * z + b = u * (z - p) + q} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hp : a * p + b = u * (p - p) + q := hclosed.mem_of_frequently_of_tendsto he ht
  obtain ⟨z, hz, hne⟩ := (frequently_nhdsWithin_iff.mp he).exists
  have hau : a = u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show z ≠ p from hne))
    linear_combination hz - hp
  refine ⟨v, hvalid, fun y ↦ ?_⟩
  subst a
  rw [ha]
  linear_combination hp

private theorem scaled_step {c : ℂ} (hn : n ≠ 0) (hr : 0 ≤ r) (hlt : r < R)
    (hC : C ≠ 0) (hg : g ∈ GG n n r r)
    (h : ∀ z ∈ closedBall c R, g (C * z) = C * diskPerm n c R z)
    (hp : p ∈ closedBall c r) :
    C * rotation n c p ∈ frameEndpoints n r (C * p) (Letter.factor n .a) := by
  apply frame_of_local hn hr hg
  have hm : ∀ᶠ z in 𝓝 (C * p), z / C ∈ ball c R := by
    have ht : Tendsto (fun z ↦ z / C) (𝓝 (C * p)) (𝓝 p) := by
      simpa [hC] using (continuousAt_id.div_const C :
        ContinuousAt (fun z : ℂ ↦ id z / C) (C * p)).tendsto
    exact ht.eventually (isOpen_ball.eventually_mem (mem_ball.mpr
      ((mem_closedBall.mp hp).trans_lt hlt)))
  filter_upwards [hm] with z hz
  have hz' := ball_subset_closedBall hz
  have he := h _ hz'
  rw [mul_div_cancel₀ _ hC, diskPerm_apply, diskRotation_of_mem hz'] at he
  rw [he, rotation, rotation, Letter.factor]
  field_simp
  ring

/-- Every reachable model frame at the physical radius has a corresponding
frame at the scaled seed. Its linear factor stays fixed. -/
theorem scaled_frame (hn : n ≠ 0) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z)
    {f : ℂ × ℂ} (hf : ReachableFrame n r p f) :
    ReachableFrame n r (C * p) (f.1, C * f.2) := by
  obtain ⟨k, hk, ha⟩ := exists_scaled_left_of_scaled_right hg h
  induction hf with
  | one => simpa using (ReachableFrame.one (p := C * p) (n := n) (r := r))
  | @step a b c _ hc hm ih =>
    have hx : C * rotation n c (a * p + b) ∈
        frameEndpoints n r (C * (a * p + b)) (Letter.factor n .a) := by
      rcases hc with rfl | rfl
      · exact scaled_step hn hr hlt hC hk ha hm
      · exact scaled_step hn hr hlt hC hg h hm
    have he := (mem_frameEndpoints_iff_reachableFrame hn).mp hx
    rw [show C * (a * p + b) = a * (C * p) + C * b by ring] at he
    convert ih.comp he using 1
    apply Prod.ext
    · rfl
    · dsimp only [rotation, Letter.factor]
      ring

/-- Scaling preserves the endpoint relation with its specified factor. -/
theorem scaled_endpoint (hn : n ≠ 0) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z)
    (hq : q ∈ frameEndpoints n r p u) : C * q ∈ frameEndpoints n r (C * p) u := by
  rw [mem_frameEndpoints_iff_reachableFrame hn] at hq ⊢
  convert scaled_frame hn hr hlt hC hg h hq using 1
  exact Prod.ext rfl (by dsimp; ring)

private theorem powers_injective (hC : C ≠ 0) (hc : ‖C‖ < 1) :
    Function.Injective fun k : ℕ ↦ C ^ k := by
  intro i j he
  apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hC) hc).injective
  simpa [norm_pow] using congrArg norm he

/-- A strictly larger model generates a whole sequence of exact nontrivial
centres at the original physical radius. The same clockwise factor works
at every power, including power zero. -/
theorem scaled_centres (hn : 1 < n) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) :
    ‖C‖ < 1 ∧ (∀ k : ℕ, C ^ k ∈ sites n r (Letter.factor n .a)) ∧
      (sites n r (Letter.factor n .a)).Infinite := by
  have hnorm := SevenOrigin.norm_lt_one hn (hr.trans_lt hlt) hlt hC hg h
  have hpow (k : ℕ) : C ^ k ∈ sites n r (Letter.factor n .a) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨[.b], ⟨mem_closedBall_self hr, mem_closedBall_self hr, trivial⟩,
        fun z ↦ by simp [globalWord, Letter.glob, Letter.center, Letter.factor, rightCenter,
          add_comm]⟩
    | succ k ih =>
      rw [pow_succ']
      exact scaled_endpoint (by omega) hr hlt hC hg h ih
  refine ⟨hnorm, hpow, (infinite_range_of_injective (powers_injective hC hnorm)).mono ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hpow i

/-- At every order above one a strictly larger scaled model forces an
infinite orbit at zero. No assumption on the interior of an orbit is needed. -/
theorem scaled_origin (hn : 1 < n) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) :
    (orbit n n r r 0).Infinite := by
  have hn₀ : n ≠ 0 := by omega
  obtain ⟨hc, hs, -⟩ := scaled_centres hn hr hlt hC hg h
  let u := Letter.factor n .a
  have hu : u ≠ 1 := (isPrimitiveRoot_factor hn₀).ne_one hn
  have hzero : (0 : ℂ) ∈ closedBall leftCenter r ∪ closedBall rightCenter r :=
    (isClosed_closedBall.union isClosed_closedBall).mem_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc)
      (Eventually.of_forall fun k ↦ subset_disks hu (hs k))
  have h₀ : (0 : ℂ) ∈ closedBall rightCenter r := by
    simpa [mem_closedBall, leftCenter, rightCenter] using hzero
  have hw (k : ℕ) : C ^ k * (1 - u) ∈ frameEndpoints n r 0 u := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      refine ⟨[.b], ⟨h₀, h₀, trivial⟩, fun z ↦ ?_⟩
      simp only [globalWord, Letter.glob, Letter.center, rightCenter, u, Letter.factor]
      ring
    | succ k ih =>
      simpa only [pow_succ', mul_assoc, mul_zero] using scaled_endpoint hn₀ hr hlt hC hg h ih
  have hi : Function.Injective fun k : ℕ ↦ C ^ k * (1 - u) := by
    intro i j he
    exact powers_injective hC hc (mul_right_cancel₀ (sub_ne_zero.mpr hu.symm) he)
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨k, rfl⟩
  exact frameEndpoints_subset_orbit hn₀ (hw k)

open Sturmian

/-- Moving an anchored placement costs at most the displacement of its base.
Irrationality forces both words to act by translations. -/
theorem Anchored.recenter {a : ℝ} (h : Anchored n r p a) (hn : n ≠ 0)
    (ha : Irrational a) (ha' : a ∈ Ioo 0 1) (hd : dist p q ≤ s - r) : Anchored n s q a := by
  intro ε hε
  obtain ⟨d, w, hd₀, hsmall, hw⟩ := h ε hε
  obtain ⟨_, _, -, he, -, -⟩ :=
    (tracks_iff_selectedCost hn ha ha'.1 ha'.2 (hw 0).pos.le w _).mp (hw 0)
  refine ⟨d, w, hd₀, hsmall, fun x ↦ ?_⟩
  have hv (i : ℕ) : WordValid n s (w (bit a x i)) (q + site d a x i) (q + site d a x i) := by
    have h' := wordValid_add (v := q - p) ((hw x).1 i)
    rw [show p + site d a x i + (q - p) = q + site d a x i by abel,
      ← dist_eq_norm, dist_comm q] at h'
    exact h'.mono (by linarith)
  refine ⟨hv, fun i ↦ ?_, infinite_range_of_injective
    ((add_right_injective q).comp (site_injective hd₀ ha x))⟩
  have hstep := (hw x).2.1 i
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid ((hw x).1 i), he, add_assoc] at hstep
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid (hv i), he, add_assoc]
  exact congrArg (q + ·) (add_left_cancel hstep)

/-- A sequence of distinct centres converging to a point yields all
irrational field slopes there at every larger radius in degree six. -/
theorem anchored_limit (hn : 3 ≤ n) (hd : n.totient = 6) (hu : u ^ 12 ≠ 1)
    {f : ℕ → ℂ} (hf : Function.Injective f) (ht : Tendsto f atTop (𝓝 p))
    (h : ∀ k, f k ∈ sites n r u) (hs : r < s)
    {a : ℝ} (ha : Irrational a) (ha' : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    Anchored n s p a := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp ht _ (show 0 < (s - r) / 24 by linarith))
  have hh := anchored_eleven hn hd hu (h N) (h (N + 1)) (hf.ne (by omega)) ha ha' hk
  exact hh.recenter (by omega) ha ha' (by
    linarith [hN N le_rfl, hN (N + 1) (by omega), dist_triangle_right (f N) (f (N + 1)) p])

/-- In degree six any such scaled copy therefore realizes arbitrarily small
placements of all admissible slopes at zero after an arbitrary enlargement. -/
theorem scaled_anchored (hn : 3 ≤ n) (hd : n.totient = 6) (hr : 0 ≤ r) (hlt : r < R)
    (hC : C ≠ 0) (hg : g ∈ GG n n r r)
    (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) (hs : r < s)
    {a : ℝ} (ha : Irrational a) (ha' : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    Anchored n s 0 a := by
  obtain ⟨hc, hpow, -⟩ := scaled_centres (by omega) hr hlt hC hg h
  have hu : Letter.factor n .a ^ 12 ≠ 1 := by
    intro he
    have hroot := isPrimitiveRoot_factor (by omega : n ≠ 0)
    have hdiv := Nat.totient_dvd_of_dvd ((hroot.pow_eq_one_iff_dvd 12).mp he)
    rw [hd] at hdiv
    exact (by decide : ¬ 6 ∣ Nat.totient 12) hdiv
  exact anchored_limit hn hd hu (powers_injective hC hc)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc) hpow hs ha ha' hk

end TDCSG.CriticalRadius.RotationCentres
