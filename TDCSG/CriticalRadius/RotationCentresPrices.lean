/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RotationCentresPairs
public import TDCSG.Continuation.Cost

/-!
# Prices of two rotation words

A finite certificate charges the maximum of the two word costs plus a
multiple of the distance between their centres. The threshold comparisons
use equality of lower bounds, so they also cover factors that never occur.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.RotationCentres

open Set Metric Family Continuation Sturmian

/-- Radii admitting a legal centre with an infinite orbit. -/
def orbitRadii (n : ℕ) (u : ℂ) : Set ℝ :=
  {r | ∃ p ∈ sites n r u, (orbit n n r r p).Infinite}

/-- Common radius plus a separation charge for two distinct centres. -/
def pairPrices (n : ℕ) (u : ℂ) (c : ℝ) : Set ℝ :=
  {s | ∃ r, ∃ p ∈ sites n r u, ∃ q ∈ sites n r u, p ≠ q ∧ s = r + c * dist p q}

/-- Charge the actual prefix costs of both words at their respective centres.
The affine identities are unrestricted. The word costs pay for all disk tests. -/
def wordPrices (n : ℕ) (u : ℂ) (c : ℝ) : Set ℝ :=
  {s | ∃ (p q : ℂ) (w v : List Letter), p ≠ q ∧
    (∀ z, globalWord n w z = u * (z - p) + p) ∧
    (∀ z, globalWord n v z = u * (z - q) + q) ∧
    s = max (wordCost n w p) (wordCost n v q) + c * dist p q}

variable {n : ℕ} {r s c : ℝ} {p q u : ℂ}

/-- For a fixed nonidentity factor, infinitude and arbitrarily close pairs
are equivalent at the same radius. -/
theorem infinite_iff_close (hu : u ≠ 1) :
    (sites n r u).Infinite ↔
      ∀ ε > 0, ∃ p ∈ sites n r u, ∃ q ∈ sites n r u, p ≠ q ∧ dist p q < ε := by
  refine ⟨fun hi _ hε ↦ close_pair hu hi hε, ?_⟩
  intro h hf
  let S := {x : ℂ × ℂ | x.1 ∈ sites n r u ∧ x.2 ∈ sites n r u ∧ x.1 ≠ x.2}
  have hs : S.Finite := (hf.prod hf).subset fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  obtain ⟨p, hp, q, hq, hne, -⟩ := h 1 one_pos
  obtain ⟨x, hx, hm⟩ := hs.isCompact.exists_isMinOn ⟨(p, q), hp, hq, hne⟩
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨a, ha, b, hb, hab, hd⟩ := h _ (dist_pos.mpr hx.2.2)
  exact hd.not_ge (hm (show (a, b) ∈ S from ⟨ha, hb, hab⟩))

/-- Prefix costs of words starting at algebraic points are algebraic.
For a nonempty list one of its finitely many prefix tests attains the cost. -/
theorem algebraic_wordCost (hn : n ≠ 0) (hp : IsAlgebraic ℚ p) (w : List Letter) :
    IsAlgebraic ℚ (wordCost n w p) := by
  rcases w with _ | ⟨l, w⟩
  · exact isAlgebraic_zero
  have hne : (prefixTests n (l :: w)).Nonempty := ⟨l.center, by simp [prefixTests]⟩
  obtain ⟨x, hx, hm⟩ := (finite_prefixTests _ _).isCompact.exists_isMaxOn hne
    (continuous_id.dist (continuous_const (y := p))).continuousOn
  have he : wordCost n (l :: w) p = dist x p := by
    apply le_antisymm
    · exact (wordCost_le_iff_prefixTests dist_nonneg _ _).mpr fun _ hy ↦ mem_closedBall.mpr (hm hy)
    · exact mem_closedBall.mp ((wordCost_le_iff_prefixTests (wordCost_nonneg _ _ _) _ _).mp
        le_rfl hx)
  rw [he]
  exact isAlgebraic_dist (isAlgebraic_of_mem_cyclotomicField (prefixTests_subset hn _ hx)) hp

private theorem at_cost {w : List Letter} (he : ∀ z, globalWord n w z = u * (z - p) + p) :
    p ∈ sites n (wordCost n w p) u :=
  ⟨w, (wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl, he⟩

/-- The inputs to the price comparison are algebraic when the charge rate is algebraic. -/
theorem algebraic_wordPrice (hn : n ≠ 0) (hu : u ≠ 1) (hc : IsAlgebraic ℚ c)
    (hr : r ∈ wordPrices n u c) : IsAlgebraic ℚ r := by
  obtain ⟨p, q, w, v, -, hw, hv, rfl⟩ := hr
  have hp := algebraic hn hu (at_cost hw)
  have hq := algebraic hn hu (at_cost hv)
  have hm : IsAlgebraic ℚ (max (wordCost n w p) (wordCost n v q)) := by
    rcases le_total (wordCost n w p) (wordCost n v q) with h | h
    · rw [max_eq_right h]; exact algebraic_wordCost hn hq v
    · rw [max_eq_left h]; exact algebraic_wordCost hn hp w
  exact hm.add (hc.mul (isAlgebraic_dist hp hq))

theorem wordPrices_subset : wordPrices n u c ⊆ pairPrices n u c := by
  rintro _ ⟨p, q, w, v, hne, hw, hv, rfl⟩
  exact ⟨_, p, mono (le_max_left _ _) (at_cost hw), q,
    mono (le_max_right _ _) (at_cost hv), hne, rfl⟩

/-- The separation charge has slack. The first centre has infinite orbit
at a radius strictly below the charged price. -/
theorem cheaper_orbit (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hc : 11 ≤ c)
    (hs : s ∈ pairPrices n u c) : ∃ t ∈ orbitRadii n u, t < s := by
  obtain ⟨r, p, hp, q, hq, hne, rfl⟩ := hs
  obtain ⟨t, ht, ht'⟩ := exists_between ((price_lt hn hu hp hne).trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right hc dist_nonneg) r))
  have hi := anchored_trace hn hu hp hq hne ht
  exact ⟨t, ⟨p, mono ((le_add_of_nonneg_right (by positivity)).trans ht.le) hp,
    (hi.infinite_ball one_pos).mono inter_subset_left⟩, ht'⟩

theorem pairPrices_subset (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hc : 11 ≤ c) :
    pairPrices n u c ⊆ orbitRadii n u := by
  intro s hs
  obtain ⟨t, ⟨p, hp, hi⟩, ht⟩ := cheaper_orbit hn hu hc hs
  exact ⟨p, mono ht.le hp, hi.mono (orbit_mono _ _ ht.le ht.le _)⟩

theorem orbitRadii_subset (hn : n ≠ 0) :
    orbitRadii n u ⊆ {r | (sites n r u).Infinite} := by
  rintro _ ⟨p, hp, hi⟩
  exact hi.mono (orbit_subset hn hp)

/-- An infinite set of centres yields two words with total price below any
strictly larger radius, even if the centres lie in different orbits. -/
theorem cheaper_words (hu : u ≠ 1) (hc : 0 < c) (hi : (sites n r u).Infinite)
    (hs : r < s) : ∃ t ∈ wordPrices n u c, t < s := by
  obtain ⟨p, hp, q, hq, hne, hd⟩ := close_pair hu hi (div_pos (sub_pos.mpr hs) hc)
  have hr : 0 ≤ r := by
    rcases subset_disks hu hp with h | h <;> exact dist_nonneg.trans (mem_closedBall.mp h)
  obtain ⟨w, hw, he⟩ := hp
  obtain ⟨v, hv, hf⟩ := hq
  have hm := max_le ((wordCost_le_iff hr).mpr hw) ((wordCost_le_iff hr).mpr hv)
  exact ⟨_, ⟨p, q, w, v, hne, he, hf, rfl⟩, by linarith [(lt_div_iff₀ hc).mp hd]⟩

/-- Every finite word price can be strictly improved by a new pair of words. -/
theorem no_minimum (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hc : 11 ≤ c)
    (hr : r ∈ wordPrices n u c) : ∃ t ∈ wordPrices n u c, t < r := by
  obtain ⟨s, hs, hsr⟩ := cheaper_orbit hn hu hc (wordPrices_subset hr)
  exact cheaper_words (fun h ↦ hu (by rw [h, one_pow])) (by linarith)
    (orbitRadii_subset hn hs) hsr

/-- The four tests have identical lower bounds. In particular their greatest
lower bounds agree whenever they exist. -/
theorem lower_bounds (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hc : 11 ≤ c) :
    lowerBounds (wordPrices n u c) = lowerBounds (pairPrices n u c) ∧
    lowerBounds (pairPrices n u c) = lowerBounds (orbitRadii n u) ∧
    lowerBounds (orbitRadii n u) = lowerBounds {r | (sites n r u).Infinite} := by
  have h₁ : lowerBounds (pairPrices n u c) ⊆ lowerBounds (wordPrices n u c) :=
    fun _ ↦ lowerBounds_mono wordPrices_subset le_rfl
  have h₂ : lowerBounds (orbitRadii n u) ⊆ lowerBounds (pairPrices n u c) :=
    fun _ ↦ lowerBounds_mono (pairPrices_subset hn hu hc) le_rfl
  have h₃ : lowerBounds {r | (sites n r u).Infinite} ⊆ lowerBounds (orbitRadii n u) :=
    fun _ ↦ lowerBounds_mono (orbitRadii_subset hn) le_rfl
  have h₄ : lowerBounds (wordPrices n u c) ⊆ lowerBounds {r | (sites n r u).Infinite} := by
    intro b hb r hr
    apply le_of_forall_gt_imp_ge_of_dense
    intro s hs
    obtain ⟨t, ht, hts⟩ := cheaper_words (fun h ↦ hu (by rw [h, one_pow]))
      (show 0 < c by linarith) hr hs
    exact (hb ht).trans hts.le
  exact ⟨Subset.antisymm (h₄.trans (h₃.trans h₂)) h₁,
    Subset.antisymm (h₁.trans (h₄.trans h₃)) h₂, Subset.antisymm (h₂.trans (h₁.trans h₄)) h₃⟩

end TDCSG.CriticalRadius.RotationCentres
