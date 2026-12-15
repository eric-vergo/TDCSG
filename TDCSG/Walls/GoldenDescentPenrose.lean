/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenDescent
public import TDCSG.Physics.SingleSeedPenrose
public import TDCSG.Walls.PinGerm
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Family.RepeatWord

/-! # Penrose crop transport from a reachable anchor -/

@[expose] public section

open Filter Metric Set TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Family TDCSG.Five
open TDCSG.Five.Label
open TDCSG.Supercritical
open scoped Topology

namespace TDCSG.Walls.FiniteCut

variable {r : ℝ} {x a : ℂ}

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- Either prescribed bounded Penrose crop, with crossing tiles included, is carried by one
fivefold orbit at all sufficiently deep golden deflations. Its directed sides use one
word per direction on the full crop. The anchor and test radius work for every crop. -/
def PenroseCropTransport (r : ℝ) (x a : ℂ) : Prop :=
  ∀ L : ℝ, ∀ᶠ k : ℕ in atTop,
    (∀ (m : ℕ) P, P ∈ rhombTiles (penroseSide m) → (P ∩ closedBall 0 L).Nonempty →
      ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ P = gridRhomb z i j ∧
        ∀ p ∈ rhombVertices z i j, a + chordScale k * p ∈ orbit 5 5 r r x) ∧
    ∀ (i : Fin 5) (forward : Bool),
      let d := if forward then dir i else -dir i
      ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * d) ∧
        ∀ p : ℂ, ‖p‖ ≤ L + 4 → ‖p + d‖ ≤ L + 4 →
          WordValid 5 r w (a + chordScale k * p) (a + chordScale k * p)

private theorem dir_mem_adjoin (i : Fin 5) : dir i ∈ O :=
  pow_mem (Algebra.subset_adjoin (mem_singleton zeta)) _

private theorem penroseSide_subset_adjoin (m : ℕ) : penroseSide m ⊆ O := by
  intro x hx
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, x ∈ penroseWindow ((-1 : ℂ) ^ m * ε) at hx
  obtain ⟨ε, hε⟩ := hx.exists
  obtain ⟨v, rfl, -⟩ := hε
  rw [proj_apply]
  exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (dir_mem_adjoin i)

/-- Entering the central increment ball by a strict path lets one use the zero-seed
translations at the reachable anchor, with a single positive radius margin for every crop. -/
theorem penroseCropTransport_of_anchor (ha : a ∈ strictOrbit 5 r x) (hR : ‖a‖ < r - R) :
    ∃ s < r, PenroseCropTransport s x a := by
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨v, hv, hvr⟩ := exists_between (show R < r - ‖a‖ by linarith)
  let s := max u (v + ‖a‖)
  have hs : s < r := max_lt hu (by linarith)
  have has : a ∈ orbit 5 5 s s x := orbit_mono 5 5 (le_max_left ..) (le_max_left ..) x hau
  refine ⟨s, hs, fun L ↦ ?_⟩
  let B := max (L + 4) 0
  obtain ⟨t, ht, h⟩ := eventually_cyclotomic_ball_zero hv B
  have hle : t + ‖a‖ ≤ s := (add_le_add ht.le le_rfl).trans (le_max_right ..)
  filter_upwards [h] with k hk
  have hword (d : ℂ) (hd : d ∈ O) :
      ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * d) ∧
        ∀ p : ℂ, ‖p‖ ≤ B → ‖p + d‖ ≤ B →
          WordValid 5 s w (a + chordScale k * p) (a + chordScale k * p) := by
    obtain ⟨w, hg, hw⟩ := hk.2 d hd
    exact ⟨w, hg, fun p hp hp' ↦ by
      simpa only [add_comm a] using (wordValid_add (v := a) (hw p hp hp')).mono hle⟩
  constructor
  · rintro m P ⟨z, i, j, hij, hz, rfl⟩ hP
    refine ⟨z, i, j, hij, rfl, fun p hp ↦ ?_⟩
    have hpB : ‖p‖ ≤ B := (by
      simpa [mem_closedBall] using
        gridRhomb_subset_of_meets hP (subset_convexHull ℝ _ hp) : ‖p‖ ≤ L + 4).trans
      (le_max_left ..)
    obtain ⟨w, hg, hw⟩ := hword p (penroseSide_subset_adjoin m (hz hp))
    have hv₀ := hw 0 (by simp [B]) (by simpa using hpB)
    have he := IntervalWalk.applyWord_eq_globalWord_of_valid hv₀
    rw [mul_zero, add_zero, hg] at he
    rw [← he]
    exact applyWord_mem_orbit _ has
  · intro i forward
    have hdir : (if forward then dir i else -dir i) ∈ O := by
      cases forward <;> simp [dir_mem_adjoin, neg_mem (dir_mem_adjoin i)]
    obtain ⟨w, hw, hv⟩ := hword _ hdir
    refine ⟨w, hw, fun p hp hp' ↦ ?_⟩
    exact hv p (hp.trans (le_max_left ..)) (hp'.trans (le_max_left ..))

/-- If the strict orbit approaches zero, an actual anchor can be chosen arbitrarily close
to zero and then kept fixed for all crop sizes, both Penrose sides and every late scale. -/
theorem penroseCropTransport_of_zero_mem_closure (hr : R < r)
    (h : 0 ∈ closure (strictOrbit 5 r x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ strictOrbit 5 r x, ‖a‖ < ε ∧ ∃ s < r, PenroseCropTransport s x a := by
  obtain ⟨a, ha, hd⟩ :=
    Metric.mem_closure_iff.mp h _ (lt_min hε (sub_pos.mpr hr))
  rw [dist_zero_left, lt_min_iff] at hd
  exact ⟨a, ha, hd.1, penroseCropTransport_of_anchor ha hd.2⟩

/-- A seed satisfying the threshold infimum formula carries the translated crops at every
radius strictly above its own threshold. -/
theorem penroseCropTransport_of_enlargedOrbitClosure
    (h : 0 ∈ enlargedOrbitClosure (T x) x) (hr : T x < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ strictOrbit 5 r x, ‖a‖ < ε ∧ ∃ s < r, PenroseCropTransport s x a := by
  have hf : (infiniteRadii 5).Nonempty := ⟨_, infinite_GG_of_infinite_orbit
    five_critical_coexistence.1⟩
  exact penroseCropTransport_of_zero_mem_closure
    (((isLeast_seedThreshold hf).2 (mem_range_self x)).trans_lt hr)
    (mem_enlargedOrbitClosure.mp h r hr) hε

private theorem pinGerm_anchor {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    zeta ^ 4 * h ∈ orbit 5 5 (T (PinGerm.y + h)) (T (PinGerm.y + h)) (PinGerm.y + h) := by
  have hm := (PinGerm.mem_orbit_iff hh _).mpr le_rfl
  rw [PinGerm.seedThreshold_add hh, orbit_eq_of_mem hm]
  exact mem_orbit_self ..

private theorem pinGerm_radius_margin {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    ‖zeta ^ 4 * h‖ < T (PinGerm.y + h) - R := by
  have hR : R ≤ 9 / 4 := by
    rw [criticalRadius_five, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  rw [PinGerm.seedThreshold_add hh, norm_mul, norm_pow, norm_zeta, one_pow, one_mul]
  linarith [(PinGerm.threshold_bounds hh).1]

/-- At the threshold itself the pin contact yields a strict decrease of norm with a
closed word. The new anchor is closer to zero than the entire forty-site strict orbit. -/
theorem pinGerm_descent_at_threshold {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    let p := PinGerm.y + h
    let a := zeta ^ 4 * h
    a ∈ orbit 5 5 (T p) (T p) p ∧ ‖a‖ < ‖p‖ ∧
      ∀ z ∈ strictOrbit 5 (T p) p, ‖a‖ < ‖z‖ := by
  have hnorm : ‖zeta ^ 4 * h‖ = ‖h‖ := by
    rw [norm_mul, norm_pow, norm_zeta, one_pow, one_mul]
  have hdist (z : ℂ) (hz : z ∈ strictOrbit 5 (T (PinGerm.y + h)) (PinGerm.y + h)) :
      ‖zeta ^ 4 * h‖ < ‖z‖ := by
    rw [PinGerm.seedThreshold_add hh] at hz
    rw [hnorm]
    linarith [PinGerm.norm_ge_of_mem_strictOrbit hh hz]
  exact ⟨pinGerm_anchor hh, hdist _ (mem_strictOrbit_self ..), hdist⟩

/-- Every seed in the known forty-site pin neighborhood satisfies the infimum formula.
Just above the sharp radius its orbit carries both deflated Penrose crops at the explicit
anchor reached by the contact word. -/
theorem pinGerm_zero_closure_and_penroseCropTransport {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    0 ∈ enlargedOrbitClosure (T (PinGerm.y + h)) (PinGerm.y + h) ∧
      ∀ r > T (PinGerm.y + h), ∃ s < r,
        PenroseCropTransport s (PinGerm.y + h) (zeta ^ 4 * h) := by
  have ha := pinGerm_anchor hh
  have hm := pinGerm_radius_margin hh
  exact ⟨zero_mem_enlargedOrbitClosure_of_norm_le (orbit_subset_enlargedOrbitClosure ha) hm.le,
    fun r hr ↦ penroseCropTransport_of_anchor ⟨_, hr, ha⟩ (by linarith)⟩

/-- Every unrestricted affine word ending within one sixteenth of zero has a strictly
valid realization from the contact anchor at the pin threshold. From the pin itself the
endpoint cost is exactly that threshold. -/
theorem pinGerm_local_unrestricted_endpoint {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000)
    {g : ℂ → ℂ} (hg : ∃ w, globalWord 5 w = g) :
    let a := zeta ^ 4 * h
    let p := PinGerm.y + h
    let t := T p
    ‖g a‖ ≤ 1 / 16 →
      a ∈ strictDomain 5 t g ∧ (disks 5).endpoint p (g a) = ENNReal.ofReal t := by
  dsimp only
  intro hnorm
  let a := zeta ^ 4 * h
  let p := PinGerm.y + h
  let t := T p
  have ht : 2489 / 1000 ≤ t := by
    simpa [t, p, PinGerm.seedThreshold_add hh] using (PinGerm.threshold_bounds hh).1
  have hR : R ≤ 9 / 4 := by
    rw [criticalRadius_five, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  have hanorm : ‖a‖ ≤ 1 / 16 := by
    simpa [a, norm_mul, norm_zeta] using hh.trans (by norm_num : (1 : ℝ) / 1000 ≤ 1 / 16)
  have hstrict : a ∈ strictDomain 5 t g := strict_of_small_orbits (by linarith)
    hg ⟨a, mem_strictOrbit_self .., hanorm⟩ ⟨g a, mem_strictOrbit_self .., hnorm⟩
  refine ⟨hstrict, endpoint_eq_of_mem (by decide) (by linarith : 0 < t) ?_ ?_⟩
  · obtain ⟨s, hs, ha⟩ := hstrict
    exact (orbit_eq_of_mem (pinGerm_anchor hh)).subset ((ha.mono hs.le).mem_orbit)
  · intro hn
    have hlower := PinGerm.norm_ge_of_mem_strictOrbit hh
      (show g a ∈ strictOrbit 5 ‖PinGerm.v + h‖ p by
        simpa only [t, p, PinGerm.seedThreshold_add hh] using hn)
    linarith

/-- At the pin threshold all corners of a sufficiently deflated crop join the pin orbit
with exactly the same access cost. Its side words already work at a smaller radius
from the contact anchor. -/
theorem pinGerm_penroseCropTransport_at_threshold {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    let p := PinGerm.y + h
    let a := zeta ^ 4 * h
    let t := T p
    ∃ s < t, PenroseCropTransport s a a ∧ PenroseCropTransport t p a ∧
      ∀ L : ℝ, ∀ᶠ k : ℕ in atTop, ∀ m P,
        P ∈ rhombTiles (penroseSide m) → (P ∩ closedBall 0 L).Nonempty →
        ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ P = gridRhomb z i j ∧
          ∀ q ∈ rhombVertices z i j,
            (disks 5).endpoint p (a + chordScale k * q) = ENNReal.ofReal t := by
  dsimp only
  let p := PinGerm.y + h
  let a := zeta ^ 4 * h
  let t := T p
  have ha : a ∈ orbit 5 5 t t p := pinGerm_anchor hh
  obtain ⟨s, hs, hc⟩ := penroseCropTransport_of_anchor
    (mem_strictOrbit_self 5 t a) (pinGerm_radius_margin hh)
  have hre : orbit 5 5 t t a = orbit 5 5 t t p := orbit_eq_of_mem ha
  have hpt : PenroseCropTransport t p a := by
    intro L
    filter_upwards [hc L] with k hk
    constructor
    · intro m P hP hL
      obtain ⟨z, i, j, hij, he, hv⟩ := hk.1 m P hP hL
      exact ⟨z, i, j, hij, he, fun q hq ↦ hre.subset (orbit_mono 5 5 hs.le hs.le a (hv q hq))⟩
    · intro i forward
      obtain ⟨w, hw, hv⟩ := hk.2 i forward
      exact ⟨w, hw, fun q hq hq' ↦ (hv q hq hq').mono hs.le⟩
  refine ⟨s, hs, hc, hpt, fun L ↦ ?_⟩
  have ht : 0 < t := by
    dsimp [t, p]
    rw [PinGerm.seedThreshold_add hh]
    linarith [(PinGerm.threshold_bounds hh).1]
  have hsmall : ∀ᶠ k in atTop, ‖chordScale k‖ * (L + 4) < 98 / 1000 :=
    (tendsto_chordScale.norm.mul_const (L + 4)).eventually_lt_const (by norm_num)
  have hanorm : ‖a‖ ≤ 1 / 1000 := by
    simpa [a, norm_mul, norm_zeta] using hh
  filter_upwards [hpt L, hsmall] with k hk hscale
  intro m P hP hL
  obtain ⟨z, i, j, hij, rfl, hverts⟩ := hk.1 m P hP hL
  refine ⟨z, i, j, hij, rfl, fun q hq ↦ endpoint_eq_of_mem (by decide) ht (hverts q hq) ?_⟩
  intro hstrict
  have hqL : ‖q‖ ≤ L + 4 := by
    simpa [mem_closedBall] using gridRhomb_subset_of_meets hL (subset_convexHull ℝ _ hq)
  have hclose : ‖a + chordScale k * q‖ ≤ 1 / 1000 + ‖chordScale k‖ * (L + 4) :=
    (norm_add_le a (chordScale k * q)).trans
      (add_le_add hanorm (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hqL (norm_nonneg _)))
  have hlower := PinGerm.norm_ge_of_mem_strictOrbit hh
    (show a + chordScale k * q ∈ strictOrbit 5 ‖PinGerm.v + h‖ p by
      simpa only [t, p, PinGerm.seedThreshold_add hh] using hstrict)
  linarith

end TDCSG.Walls.FiniteCut
