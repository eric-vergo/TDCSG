/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameChain
import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.CriticalRadius.SegmentAttainment

/-!
# Approximating orbit closures by chains at a smaller radius

When the radius decreases to `R`, every active turn on an infinite orbit lies close to
one of the same letter on an infinite orbit at `R`. The resulting chains retain the
linear factor of the approximating words.
-/

@[expose] public section

open Filter Metric Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {R ε : ℝ} {x y α : ℂ}

/-- Every turn on an infinite orbit at a sufficiently close larger radius has a nearby
source with the same turn active on an infinite orbit at the original radius. -/
theorem eventually_approx_activeTurn (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] R, ∀ (l : Letter) (p : ℂ), p ∈ closedBall l.center s →
      (orbit n n s s p).Infinite →
      ∃ q ∈ closedBall l.center R, (orbit n n R R q).Infinite ∧ dist p q < ε := by
  let : Finite Letter := Finite.of_injective
    (fun l ↦ (match l with | .a => 0 | .aInv => 1 | .b => 2 | .bInv => 3 : Fin 4))
    (by
      intro l l' h
      cases l <;> cases l' <;> first | rfl | contradiction)
  apply Filter.eventually_all.2
  intro l
  let A := {p : ℂ | p ∈ closedBall l.center R ∧ (orbit n n R R p).Infinite}
  -- The projection of this compact set records the radii admitting a turn far from `A`.
  let K := (Icc R (R + 1) ×ˢ closedBall l.center (R + 1)) ∩
    ({p : ℝ × ℂ | dist p.2 l.center ≤ p.1} ∩
      ({p : ℝ × ℂ | (orbit n n p.1 p.1 p.2).Infinite} ∩
        Prod.snd ⁻¹' (thickening ε A)ᶜ))
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right <|
      (isClosed_le (continuous_snd.dist continuous_const) continuous_fst).inter <|
        (isClosed_infinite_orbit_radius_seed n).inter <|
          isOpen_thickening.isClosed_compl.preimage continuous_snd
  have hR : R ∉ Prod.fst '' K := by
    rintro ⟨⟨s, p⟩, hp, hsr⟩
    change s = R at hsr
    subst s
    exact hp.2.2.2 (self_subset_thickening hε A ⟨mem_closedBall.2 hp.2.1, hp.2.2.1⟩)
  have hnear : ∀ᶠ s in 𝓝[>] R, s ∈ Ioo R (R + 1) :=
    (nhdsGT_basis R).mem_of_mem (lt_add_one R)
  have hnot : ∀ᶠ s in 𝓝[>] R, s ∉ Prod.fst '' K :=
    nhdsWithin_le_nhds ((hK.image continuous_fst).isClosed.isOpen_compl.mem_nhds hR)
  filter_upwards [hnear, hnot] with s hs hbad p hp hpi
  have hmem : p ∈ thickening ε A := by
    by_contra h
    exact hbad ⟨(s, p), ⟨⟨⟨hs.1.le, hs.2.le⟩, closedBall_subset_closedBall hs.2.le hp⟩,
      mem_closedBall.1 hp, hpi, h⟩, rfl⟩
  obtain ⟨q, hq, hd⟩ := mem_thickening_iff.1 hmem
  exact ⟨q, hq.1, hq.2, hd⟩

private theorem infinite_orbit_glob_of_mem_closedBall {r : ℝ} {l : Letter} {p : ℂ}
    (hp : p ∈ closedBall l.center r) (h : (orbit n n r r p).Infinite) :
    (orbit n n r r (l.glob n p)).Infinite := by
  rw [← l.perm_apply_of_mem hp, orbit_eq_of_mem
    (apply_mem_orbit (l.perm_mem_GG n r) (mem_orbit_self n n r r p))]
  exact h

private theorem dist_letter_glob (n : ℕ) (l : Letter) (p q : ℂ) :
    dist (l.glob n p) (l.glob n q) = dist p q := by
  simp only [dist_eq_norm, Letter.glob, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, norm_mul, l.norm_factor, one_mul]

/-- A valid word between infinite seeds descends to a chain between nearby seeds
with the same factor when each of its active turns admits a close approximation. -/
theorem frameChain_of_near_valid_word {s : ℝ} {w : List Letter} {p b : ℂ}
    (hn : n ≠ 0)
    (happrox : ∀ (l : Letter) (p : ℂ), p ∈ closedBall l.center s →
      (orbit n n s s p).Infinite →
      ∃ q ∈ closedBall l.center R, (orbit n n R R q).Infinite ∧ dist p q < ε / 2)
    (hw : WordValid n s w p p) (hα : ∀ z, globalWord n w z = α * z + b)
    (hp : (orbit n n s s p).Infinite)
    (hx : (orbit n n R R x).Infinite) (hy : (orbit n n R R y).Infinite)
    (hxp : dist x p < ε / 2) (hpy : dist (globalWord n w p) y < ε / 2) :
    FrameChain n R ε x y α := by
  induction w generalizing p x α b with
  | nil =>
    have he : α = 1 := by
      have h₁ := hα 1
      have h₀ := hα 0
      simp only [globalWord, mul_one, mul_zero, zero_add] at h₁ h₀
      linear_combination h₀ - h₁
    rw [he]
    change dist p y < ε / 2 at hpy
    exact .jump hx hy ((dist_triangle x p y).trans_lt (by linarith [hpy]))
  | cons l w ih =>
    obtain ⟨q, hq, hqi, hpq⟩ := happrox l p hw.1 hp
    have hjump : FrameChain n R ε x q 1 :=
      .jump hx hqi ((dist_triangle x p q).trans_lt (by linarith))
    have hturn : FrameChain n R ε q (l.glob n q) (l.factor n) :=
      .frame hqi ⟨[l], ⟨hq, hq, trivial⟩, fun z ↦ by
        simp only [globalWord, Letter.glob]
        ring⟩
    obtain ⟨β, c, -, hβ⟩ := exists_reachableFrame_of_wordValid hn hw.2.2
    have hcomp (z : ℂ) : globalWord n (l :: w) z =
        (β * l.factor n) * z + (β * (l.center - l.factor n * l.center) + c) := by
      rw [globalWord, hβ, Letter.glob]
      ring
    have heq (z : ℂ) := (hα z).symm.trans (hcomp z)
    have he : α = β * l.factor n := by linear_combination heq 1 - heq 0
    have htail := ih hw.2.2 hβ (infinite_orbit_glob_of_mem_closedBall hw.1 hp)
      (infinite_orbit_glob_of_mem_closedBall hq hqi)
      (by rwa [dist_letter_glob, dist_comm]) hpy
    rw [he]
    simpa only [mul_one] using (hjump.trans hturn).trans htail

/-- An orbit closure at a sufficiently close larger radius is approximated by chains at
`R` with the same linear factor, uniformly in the seeds and factor. -/
theorem exists_gt_frameChain_of_mem_closure_frameEndpoints (hε : 0 < ε) :
    ∃ s > R, ∀ {x y α : ℂ}, (orbit n n R R x).Infinite → (orbit n n R R y).Infinite →
      y ∈ closure (frameEndpoints n s x α) → FrameChain n R ε x y α := by
  obtain ⟨s₁, hs₁, hnear⟩ := (nhdsGT_basis R).eventually_iff.1
    (eventually_approx_activeTurn (n := n) (R := R) (half_pos hε))
  obtain ⟨s, hRs, hs⟩ := exists_between hs₁
  refine ⟨s, hRs, fun {x y α} hx hy hyc ↦ ?_⟩
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨z, ⟨w, hw, hα⟩, hd⟩ := Metric.mem_closure_iff.1 hyc _ (half_pos hε)
  have hz : globalWord n w x = z := by simp [hα]
  refine frameChain_of_near_valid_word hn (hnear ⟨hRs, hs⟩) hw
    (b := z - α * x) (fun p ↦ by rw [hα p]; ring)
    (hx.mono (orbit_mono n n hRs.le hRs.le x)) hx hy ?_ ?_
  · simpa only [dist_self] using half_pos hε
  · rwa [hz, dist_comm]

/-- At a sufficiently close larger radius, every infinite-orbit seed of radius `R`
in an orbit closure from another such seed is joined to it by an `ε`-chain at `R`. -/
theorem exists_gt_exists_frameChain_of_mem_closure_orbit (hε : 0 < ε) :
    ∃ s > R, ∀ {x y : ℂ}, (orbit n n R R x).Infinite → (orbit n n R R y).Infinite →
      y ∈ closure (orbit n n s s x) → ∃ α, FrameChain n R ε x y α := by
  obtain ⟨t, ht, hchain⟩ := exists_gt_frameChain_of_mem_closure_frameEndpoints (n := n) hε
  obtain ⟨s, hs, hst⟩ := exists_between ht
  refine ⟨s, hs, fun {x y} hx hy hyc ↦ ?_⟩
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  have hyu (u : ℝ) (hu : s < u) : y ∈ closure (orbit n n u u x) :=
    closure_mono (orbit_mono n n hu.le hu.le x) hyc
  obtain ⟨α, -, hα⟩ := exists_factor_of_forall_gt_mem_closure_orbit hn hyu
  exact ⟨α, hchain hx hy (hα t hst)⟩

/-- A limit of frame endpoints of a fixed factor at every larger radius admits
arbitrarily fine chains of that factor at `R`. -/
theorem frameChain_of_forall_gt_mem_closure_frameEndpoints
    (hx : (orbit n n R R x).Infinite) (hy : (orbit n n R R y).Infinite)
    (h : ∀ s > R, y ∈ closure (frameEndpoints n s x α)) (hε : 0 < ε) :
    FrameChain n R ε x y α := by
  obtain ⟨s, hs, hc⟩ := exists_gt_frameChain_of_mem_closure_frameEndpoints
    (n := n) (R := R) hε
  exact hc hx hy (h s hs)

/-- Points in the same orbit of an infinite-orbit seed admit a chain with no jumps. -/
theorem exists_frameChain_of_mem_orbit (hx : (orbit n n R R x).Infinite)
    (hy : y ∈ orbit n n R R x) : ∃ α, FrameChain n R ε x y α := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  rw [← image_reachableFrames_eq_orbit hn] at hy
  obtain ⟨⟨α, b⟩, hf, rfl⟩ := hy
  refine ⟨α, .frame hx ((mem_frameEndpoints_iff_reachableFrame hn).2 ?_)⟩
  change ReachableFrame n R x (α, α * x + b - α * x)
  rwa [add_sub_cancel_left]

/-- Orbit closure membership at every larger radius gives arbitrarily fine chains
between infinite-orbit seeds at `R`. One factor suffices for all jump bounds. -/
theorem exists_factor_frameChain_of_forall_gt_mem_closure_orbit
    (hx : (orbit n n R R x).Infinite) (h : ∀ s > R, y ∈ closure (orbit n n s s x)) :
    ∃ α, ∀ ε > 0, FrameChain n R ε x y α := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨α, -, hα⟩ := exists_factor_of_forall_gt_mem_closure_orbit hn h
  exact ⟨α, fun _ ↦ frameChain_of_forall_gt_mem_closure_frameEndpoints hx
    (infinite_orbit_of_forall_gt_mem_closure_orbit hx h) hα⟩

/-- Two infinite-orbit seeds admit arbitrarily fine chains precisely when they cannot
be separated by a relatively clopen orbit-invariant set. -/
theorem forall_pos_exists_frameChain_iff_forall_isCompact_invariant
    (hx : (orbit n n R R x).Infinite) :
    (∀ ε > 0, ∃ α, FrameChain n R ε x y α) ↔
      ∀ U : Set ℂ, IsCompact U → IsCompact ({z : ℂ | (orbit n n R R z).Infinite} \ U) →
        (∀ z ∈ U, orbit n n R R z ⊆ U) → x ∈ U → y ∈ U := by
  let X := {z : ℂ | (orbit n n R R z).Infinite}
  constructor
  · intro h U hU hV hinv hxU
    obtain ⟨δ, hδ, hdis⟩ := disjoint_sdiff_right.exists_thickenings hU hV.isClosed
    obtain ⟨α, hchain⟩ := h δ hδ
    clear h hx
    induction hchain with
    | refl => exact hxU
    | frame hx hframe =>
      have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
      exact hinv _ hxU (frameEndpoints_subset_orbit hn hframe)
    | jump hx hy hd =>
      by_contra hyU
      exact Set.disjoint_left.1 hdis (mem_thickening_iff.2 ⟨_, hxU, by rwa [dist_comm]⟩)
        (self_subset_thickening hδ _ ⟨hy, hyU⟩)
    | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hxU)
  · intro h ε hε
    let U := {z : ℂ | ∃ α, FrameChain n R ε x z α}
    have hUX : U ⊆ X := fun _ ⟨_, hc⟩ ↦ hc.infinite_right
    have hclosedU : IsClosed U := by
      refine isClosed_of_closure_subset fun z hz ↦ ?_
      have hzX := (isClosed_setOf_infinite_orbit n R).closure_subset (closure_mono hUX hz)
      obtain ⟨w, ⟨α, hw⟩, hd⟩ := Metric.mem_closure_iff.1 hz ε hε
      exact ⟨_, hw.trans (.jump hw.infinite_right hzX (by rwa [dist_comm]))⟩
    have hclosedV : IsClosed (X \ U) := by
      refine isClosed_of_closure_subset fun z hz ↦ ⟨?_, ?_⟩
      · exact (isClosed_setOf_infinite_orbit n R).closure_subset
          (closure_mono sdiff_subset hz)
      · intro ⟨α, hzU⟩
        obtain ⟨w, ⟨hwX, hwU⟩, hd⟩ := Metric.mem_closure_iff.1 hz ε hε
        exact hwU ⟨_, hzU.trans (.jump hzU.infinite_right hwX hd)⟩
    have hX := isCompact_setOf_infinite_orbit n R
    refine h U (hX.of_isClosed_subset hclosedU hUX)
      (hX.of_isClosed_subset hclosedV sdiff_subset) ?_ ⟨1, .refl hx⟩
    rintro z ⟨α, hz⟩ w hw
    obtain ⟨β, hzw⟩ := exists_frameChain_of_mem_orbit (ε := ε) hz.infinite_right hw
    exact ⟨_, hz.trans hzw⟩

/-- Independent small frame shifts at all infinite-orbit seeds allow every arbitrarily
fine chain to be followed in orbit closures at larger radii. -/
theorem forall_gt_mem_closure_orbit_iff_forall_pos_exists_frameChain_of_hasSmallFrameBasis
    (hx : (orbit n n R R x).Infinite)
    (hb : ∀ z, (orbit n n R R z).Infinite → HasSmallFrameBasis n R z) :
    (∀ s > R, y ∈ closure (orbit n n s s x)) ↔
      ∀ ε > 0, ∃ α, FrameChain n R ε x y α := by
  constructor
  · intro h ε hε
    obtain ⟨α, hc⟩ := exists_factor_frameChain_of_forall_gt_mem_closure_orbit hx h
    exact ⟨α, hc ε hε⟩
  · intro h s hs
    obtain ⟨α, hc⟩ := h (s - R) (sub_pos.2 hs)
    have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
    exact closure_mono (frameEndpoints_subset_orbit hn)
      (hc.mem_closure_frameEndpoints_le hb (sub_pos.2 hs) (by linarith))

end TDCSG.CriticalRadius

end
