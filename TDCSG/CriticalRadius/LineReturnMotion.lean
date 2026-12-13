/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalChain

/-!
# Return covers on a moved line

A finite family of horizontal returns that sends an open interval into a strictly interior
closed interval at a transcendental radius gives a return cover at a smaller radius.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- Strict activity on a compact set can be witnessed at a common smaller radius when
each choice of active centres is allowed on an open set. -/
theorem exists_lt_radius_of_strict_activity_cover {X ι : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℂ} (hf : Continuous f)
    {F : ι → Finset ℂ} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) {r : ℝ}
    (hcover : ∀ x ∈ K, ∃ i, (∀ c ∈ F i, dist (f x) c < r) ∧ x ∈ U i) :
    ∃ s < r, ∀ x ∈ K, ∃ i, (∀ c ∈ F i, dist (f x) c ≤ s) ∧ x ∈ U i := by
  classical
  have hlt : ∀ᶠ s in 𝓝[<] r, s < r := eventually_mem_nhdsWithin
  have hlocal (x : K) : ∃ s < r, ∃ i, (∀ c ∈ F i, dist (f x) c < s) ∧ (x : X) ∈ U i := by
    obtain ⟨i, hi, hx⟩ := hcover x x.property
    have htests : ∀ᶠ s in 𝓝[<] r, ∀ c ∈ F i, dist (f x) c < s :=
      (F i).eventually_all.2 fun c hc ↦ nhdsWithin_le_nhds (Ioi_mem_nhds (hi c hc))
    obtain ⟨s, hsr, hs⟩ := (hlt.and htests).exists
    exact ⟨s, hsr, i, hs, hx⟩
  choose ρ hρ i hi hix using hlocal
  let V (x : K) := (⋂ c ∈ F (i x), f ⁻¹' ball c (ρ x)) ∩ U (i x)
  have hV (x : K) : IsOpen (V x) :=
    (isOpen_biInter_finset fun _ _ ↦ isOpen_ball.preimage hf).inter (hU _)
  have hxV (x : K) : (x : X) ∈ V x :=
    ⟨mem_iInter₂.2 fun c hc ↦ hi x c hc, hix x⟩
  obtain ⟨E, hE⟩ := hK.elim_finite_subcover V hV fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have hbelow : ∀ᶠ s in 𝓝[<] r, ∀ x ∈ E, ρ x < s :=
    E.eventually_all.2 fun x _ ↦ nhdsWithin_le_nhds (Ioi_mem_nhds (hρ x))
  obtain ⟨s, hsr, hs⟩ := (hlt.and hbelow).exists
  refine ⟨s, hsr, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hE hx)
  refine ⟨i y, fun c hc ↦ ?_, hxy.2⟩
  have hdist : dist (f x) c < ρ y := mem_iInter₂.1 hxy.1 c hc
  exact (hdist.trans (hs y hy)).le

namespace IntervalWalk

/-- A finite family of returns into the interior of its domain persists on a compact
interval after moving the line and decreasing the transcendental radius. -/
theorem exists_lt_radius_of_interval_return_cover {ι : Type*} [Finite ι]
    {F : ι → Finset ℂ} {d : ι → ℝ} {A a b B r y : ℝ}
    (hr : ¬ IsAlgebraic ℚ r) (halg : ∀ i c, c ∈ F i → IsAlgebraic ℚ c)
    (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hcover : ∀ x ∈ Ioo A B, ∃ i, Valid (F i) r y x ∧ x + d i ∈ Icc a b) :
    ∃ s < r, ∃ y' l u : ℝ, l ≤ u ∧
      ∀ x ∈ Icc l u, ∃ i, Valid (F i) s y' x ∧ x + d i ∈ Icc l u := by
  classical
  let l := (A + a) / 2
  let u := (b + B) / 2
  let K := Icc l u
  have hK : IsCompact K := isCompact_Icc
  have hlu : l ≤ u := by dsimp [l, u]; linarith only [hAa, hab, hbB]
  let η := min (min (l - A) (B - u)) (min (a - l) (u - b))
  have hη : 0 < η := lt_min
    (lt_min (by dsimp [l]; linarith) (by dsimp [u]; linarith))
    (lt_min (by dsimp [l]; linarith) (by dsimp [u]; linarith))
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  have hηouter : η ≤ min (l - A) (B - u) := min_le_left _ _
  have hηinner : η ≤ min (a - l) (u - b) := min_le_right _ _
  have hεA : ε ≤ l - A := (half_le_self hη.le).trans (hηouter.trans (min_le_left _ _))
  have hεB : ε ≤ B - u := (half_le_self hη.le).trans (hηouter.trans (min_le_right _ _))
  have hεl : 2 * ε ≤ a - l := by
    dsimp only [ε]
    linarith only [hηinner.trans (min_le_left _ _)]
  have hεu : 2 * ε ≤ u - b := by
    dsimp only [ε]
    linarith only [hηinner.trans (min_le_right _ _)]
  let S : Set ℂ := {c | IsAlgebraic ℚ c}
  let T : Set ℂ := ⋃ i, (F i : Set ℂ)
  have hT : T.Finite := finite_iUnion fun i ↦ (F i).finite_toSet
  have hTS : T ⊆ S := by
    intro c hc
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact halg i c hi
  obtain ⟨e, he⟩ := exists_movable_of_not_isAlgebraic (S := S) (fun _ hc ↦ hc) hr y
  choose δ hδ hmove using fun x : K ↦ he.exists_nearby_transfer (x : ℝ) hT hTS hε
  obtain ⟨E, hE⟩ := hK.elim_finite_subcover (fun x : K ↦ ball (x : ℝ) (min (δ x) ε))
    (fun _ ↦ isOpen_ball) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (lt_min (hδ ⟨x, hx⟩) hε)⟩
  have htbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ E, t < δ x :=
    E.eventually_all.2 fun x _ ↦ nhdsWithin_le_nhds (Iio_mem_nhds (hδ x))
  have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, htb⟩ := (htpos.and htbound).exists
  let y' := y + t * e
  have hstrict (z : ℝ) (hz : z ∈ K) :
      ∃ i, (∀ c ∈ F i, dist (linePoint z y') c < r) ∧ z + d i ∈ Ioo l u := by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hE hz)
    have hzx' : |z - (x : ℝ)| < min (δ x) ε := by
      simpa only [mem_ball, Real.dist_eq] using hzx
    obtain ⟨w, hw, hwz⟩ := hmove x z (hzx'.trans_le (min_le_left _ _)) t ht (htb x hx)
    have hzw₁ := (abs_lt.1 (hzx'.trans_le (min_le_right _ _))).1
    have hzw₂ := (abs_lt.1 (hzx'.trans_le (min_le_right _ _))).2
    have hw₁ := (abs_lt.1 hw).1
    have hw₂ := (abs_lt.1 hw).2
    have hx₁ : l ≤ (x : ℝ) := x.property.1
    have hx₂ : (x : ℝ) ≤ u := x.property.2
    have hwAB : w ∈ Ioo A B :=
      ⟨by linarith only [hw₁, hx₁, hεA], by linarith only [hw₂, hx₂, hεB]⟩
    obtain ⟨i, hi, hwi⟩ := hcover w hwAB
    refine ⟨i, fun c hc ↦ hwz c (mem_iUnion_of_mem i hc) (hi c hc), ?_⟩
    exact ⟨by linarith only [hεl, hzw₁, hw₂, hwi.1], by linarith only [hεu, hzw₂, hw₁, hwi.2]⟩
  have hf : Continuous (fun z : ℝ ↦ linePoint z y') :=
    continuous_linePoint.comp (continuous_id.prodMk continuous_const)
  have hU (i : ι) : IsOpen {z : ℝ | z + d i ∈ Ioo l u} :=
    isOpen_Ioo.preimage (continuous_id.add continuous_const)
  obtain ⟨s, hs, h⟩ := exists_lt_radius_of_strict_activity_cover hK hf hU hstrict
  refine ⟨s, hs, y', l, u, hlu, fun z hz ↦ ?_⟩
  obtain ⟨i, hi, hit⟩ := h z hz
  exact ⟨i, hi, Ioo_subset_Icc_self hit⟩

end IntervalWalk

end TDCSG.CriticalRadius

end
