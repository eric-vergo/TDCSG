/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.StarCodeCloud
public import TDCSG.Walls.StarWalk
import TDCSG.Walls.StarFinite
import TDCSG.CriticalRadius.Five

/-!
# The sharp radius for bounded Penrose edge words

For each one-sided Penrose set, a complex affine encoding of the internal coordinate
with nonzero multiplier can realize every positive basis edge by a word of uniformly
bounded length if and only if `criticalRadius 5 < r`. Each word is allowed to depend
on the full source label and direction. At and below the threshold no placement,
orientation or nonzero scale works.
-/

@[expose] public section

open Filter TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- Every positive basis edge on a fixed side has a word under the affine internal
encoding `x ↦ c + d * x`, with one length bound for the whole graph. -/
def BoundedStarEdgeWords (k : ℕ) (r : ℝ) (c d : ℂ) (B : ℕ) : Prop :=
  ∀ a : Label, proj a ∈ penroseSide k → ∀ i, proj (a + basis i) ∈ penroseSide k →
    ∃ w : List Letter, w.length ≤ B ∧
      applyWord 5 r w (c + d * internal a) = c + d * internal (a + basis i)

private theorem criticalRadius_lt_of_pos {k : ℕ} {r : ℝ} (hr : 0 < r) {c d : ℂ} (hd : d ≠ 0)
    {B : ℕ} (h : BoundedStarEdgeWords k r c d B) : criticalRadius 5 < r := by
  obtain ⟨E, hE, hstrict⟩ := star_strict_compact hr c d hd B h
  obtain ⟨K, hK, hball, hdisj, hwalk⟩ := exists_starWalk_compact E hE
  obtain ⟨s, hs, hstep⟩ := hstrict K hK hball hdisj
  obtain ⟨p, hp⟩ := hwalk s c d hd hstep
  exact (criticalRadius_le (infinite_GG_of_infinite_orbit hp)).trans_lt hs

/-- Bounded edge words under any injective complex affine internal encoding
require a radius strictly above the fivefold critical radius. -/
theorem BoundedStarEdgeWords.criticalRadius_lt {k : ℕ} {r : ℝ} {c d : ℂ} (hd : d ≠ 0)
    {B : ℕ} (h : BoundedStarEdgeWords k r c d B) : criticalRadius 5 < r := by
  by_cases hr : 0 < r
  · exact criticalRadius_lt_of_pos hr hd h
  have hR : 0 < criticalRadius 5 := by
    rw [criticalRadius_five]
    exact Real.sqrt_pos.mpr (by positivity)
  have hbot : GG 5 5 r r = ⊥ := GG_eq_bot_of_eq_one
    (diskPerm_eq_one_of_nonpos _ _ (le_of_not_gt hr))
    (diskPerm_eq_one_of_nonpos _ _ (le_of_not_gt hr))
  have h' : BoundedStarEdgeWords k (criticalRadius 5) c d 0 := by
    intro a ha i hi
    obtain ⟨w, -, hw⟩ := h a ha i hi
    have hm := applyWord_mem_orbit w (mem_orbit_self 5 5 r r (c + d * internal a))
    rw [hw] at hm
    obtain ⟨g, hg, he⟩ := hm
    rw [hbot, Subgroup.mem_bot] at hg
    exact ⟨[], by simp, by simpa [hg, applyWord] using he⟩
  exact False.elim ((lt_irrefl _) (criticalRadius_lt_of_pos hR hd h'))

/-- A radius admits a uniformly bounded choice of edge words for some injective
affine internal encoding precisely when it exceeds the critical radius. -/
theorem exists_boundedStarEdgeWords_iff (k : ℕ) (r : ℝ) :
    (∃ c d : ℂ, d ≠ 0 ∧ ∃ B : ℕ, BoundedStarEdgeWords k r c d B) ↔
      criticalRadius 5 < r := by
  constructor
  · rintro ⟨c, d, hd, B, h⟩
    exact h.criticalRadius_lt hd
  · intro hr
    obtain ⟨s, hs, ρ, hρ, hh⟩ := eventually_starCloudWords hr
    obtain ⟨n, hn⟩ := hh.exists
    let c := -Cyc.embed pointE
    let d := chordScale n
    have hstep (i : Fin 5) : ∃ w : List Letter, ∀ a : Label, proj a ∈ penroseSide k →
        applyWord 5 r w (c + d * internal a) = c + d * internal (a + basis i) := by
      obtain ⟨w, -, hw⟩ := hn.step (basis i) ⟨i, Or.inl rfl⟩
      refine ⟨w, fun a ha ↦ ?_⟩
      have he := (hw k (proj a) ha 0 (by simpa using hρ.le) r hs.le).2
      simpa only [c, d, ← map_add, starCloud_proj, add_zero] using he
    choose w hw using hstep
    refine ⟨c, d, chordScale_ne_zero n, Finset.univ.sup (fun i ↦ (w i).length), ?_⟩
    exact fun a ha i _ ↦
      ⟨w i, Finset.le_sup (f := fun j ↦ (w j).length) (Finset.mem_univ i), hw i a ha⟩

end TDCSG.Five.Label

end
