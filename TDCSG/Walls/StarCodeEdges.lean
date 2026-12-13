/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarCode
import TDCSG.Continuation.AttainmentExact
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# A finite family of words for all Penrose edges

There are a radius `s < necklaceRadius 5` and a finite set of words realizing each
translation by `±starCode (basis i)` at every seed of norm at most `1/50` at radius `s`.
Consequently a single word-length bound works for every one-sided edge, arbitrary
common offsets of norm at most `1/100` and every `r ≥ necklaceRadius 5`.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Continuation

namespace TDCSG.Five.Label

local notation "S" => necklaceRadius 5

/-- A unit step in a pentagrid direction between vertices of the same one-sided set. -/
def PenroseEdge (k : ℕ) (x y : ℂ) : Prop :=
  x ∈ penroseSide k ∧ y ∈ penroseSide k ∧ ∃ i, y = x + dir i ∨ x = y + dir i

private theorem small_endpoint {x : ℂ} (hx : ‖x‖ ≤ 1 / 20) :
    x ∈ openUnion S ∧ x ∉ fiveNecklace := by
  have hd : dist x leftCenter ≤ 1 + 1 / 20 := by
    rw [leftCenter, dist_eq_norm, sub_neg_eq_add]
    linarith [norm_add_le x 1, norm_one (α := ℂ)]
  exact ⟨Or.inl (mem_ball.mpr (by linarith [two_lt_necklaceRadius_five])),
    core_not_necklace (Or.inl (mem_closedBall.mpr hd))⟩

/-- A prescribed small translation has a finite word cover with uniform strict slack
on the entire closed seed ball. -/
theorem starCode_translation_menu {a : Label} (ha : ‖internal a‖ ≤ 3) :
    ∃ s < S, ∃ W : Finset (List Letter), ∀ x : ℂ, ‖x‖ ≤ 1 / 50 →
      ∃ w ∈ W, (∀ z, globalWord 5 w z = z + starCode a) ∧ WordValid 5 s w x x := by
  classical
  let K := closedBall (0 : ℂ) (1 / 50)
  obtain ⟨v, hv⟩ := starCode_word a
  have hs (x : K) : x.val ∈ strictDomain 5 S (fun z ↦ z + starCode a) := by
    have hx : ‖x.val‖ ≤ 1 / 50 := by
      simpa only [K, mem_closedBall, dist_zero_right] using x.property
    have hy := norm_starCode_le ha
    obtain ⟨hx₁, hx₂⟩ := small_endpoint (x := x.val) (by linarith)
    obtain ⟨hy₁, hy₂⟩ := small_endpoint (x := x.val + starCode a)
      (by linarith [norm_add_le x.val (starCode a)])
    exact strict_of_supercritical_endpoints five_admissible (.inr ⟨rfl, rfl⟩)
      ⟨v, funext hv⟩ hx₁ hy₁ (fun _ _ ↦ hx₂) (fun _ _ ↦ hy₂)
  have hw (x : K) : ∃ w, (∀ z, globalWord 5 w z = z + starCode a) ∧
      ∃ s < S, wordCost 5 w x.val < s := by
    obtain ⟨t, ht, w, he, hv'⟩ := hs x
    obtain ⟨s, hts, hsr⟩ := exists_between
      (max_lt ht (show 0 < S by linarith [two_lt_necklaceRadius_five]))
    exact ⟨w, congrFun he, s, hsr, lt_of_le_of_lt
      ((wordCost_le_iff (le_max_right t 0)).mpr (hv'.mono (le_max_left t 0))) hts⟩
  choose w he s ht hc using hw
  let U (x : K) := {y : ℂ | wordCost 5 (w x) y < s x}
  have ho (x : K) : IsOpen (U x) :=
    isOpen_lt (lipschitzWith_wordCost 5 (w x)).continuous continuous_const
  have hcov : K ⊆ ⋃ x : K, U x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hc ⟨x, hx⟩⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U ho hcov
  obtain ⟨j, hj, -⟩ := mem_iUnion₂.mp (hF (mem_closedBall_self (by norm_num)))
  obtain ⟨i, -, hi⟩ := F.exists_max_image s ⟨j, hj⟩
  refine ⟨s i, ht i, F.image w, fun x hx ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.mp (hF (show x ∈ K by simpa [K, mem_closedBall] using hx))
  have hle : wordCost 5 (w b) x ≤ s i := (show wordCost 5 (w b) x < s b from hb').le.trans
    (hi b hb)
  exact ⟨w b, Finset.mem_image_of_mem _ hb, he b,
    (wordCost_le_iff ((wordCost_nonneg ..).trans hle)).mp hle⟩

/-- One finite set of words and one radius below contact work for all ten directed steps. -/
theorem starCode_edge_menu :
    ∃ s < S, ∃ W : Finset (List Letter), ∀ (x : ℂ), ‖x‖ ≤ 1 / 50 →
      ∀ (i : Fin 5) (d : ℂ), d = starCode (basis i) ∨ d = -starCode (basis i) →
      ∃ w ∈ W, (∀ z, globalWord 5 w z = z + d) ∧ WordValid 5 s w x x := by
  classical
  let step (j : Bool × Fin 5) := if j.1 then basis j.2 else -basis j.2
  have hs (j : Bool × Fin 5) : ‖internal (step j)‖ ≤ 3 := by
    unfold step
    split <;> norm_num [internal_neg, internal_basis, norm_pow]
  choose s ht F hF using fun j ↦ starCode_translation_menu (hs j)
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image s Finset.univ_nonempty
  refine ⟨s j, ht j, Finset.univ.biUnion F, fun x hx i d hd ↦ ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : Bool, d = starCode (step (b, i)) := by
    rcases hd with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, by simp [step]⟩
  obtain ⟨w, hw, he, hv⟩ := hF (b, i) x hx
  exact ⟨w, Finset.mem_biUnion.mpr ⟨(b, i), Finset.mem_univ _, hw⟩, he,
    hv.mono (hj _ (Finset.mem_univ _))⟩

theorem PenroseEdge.displacement {k : ℕ} {x y : ℂ} (h : PenroseEdge k x y) :
    ∃ i, starVertex y - starVertex x = starCode (basis i) ∨
      starVertex y - starVertex x = -starCode (basis i) := by
  obtain ⟨hx, hy, i, hxy⟩ := h
  have hdir {a : ℂ} (ha : a ∈ penroseSide k) :
      starVertex (a + dir i) = starVertex a + starCode (basis i) := by
    obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide ha
    rw [← proj_basis, ← map_add, starVertex_proj, map_add, starVertex_proj]
  refine ⟨i, ?_⟩
  rcases hxy with rfl | rfl
  · left
    rw [hdir hx, add_sub_cancel_left]
  · right
    rw [hdir hy, ← sub_sub, sub_self, zero_sub]

/-- A uniform strict radius and finite menu realize the directed edges of both one-sided
vertex sets with any common offset of norm at most one hundredth. -/
theorem starVertex_edge_menu :
    ∃ s < S, ∃ W : Finset (List Letter), ∀ {k : ℕ} {x y : ℂ}, PenroseEdge k x y →
      ∀ u : ℂ, ‖u‖ ≤ 1 / 100 → ∃ w ∈ W, WordValid 5 s w (starVertex x + u) (starVertex x + u) ∧
        ∀ z, globalWord 5 w (starVertex x + z) = starVertex y + z := by
  obtain ⟨s, hs, W, hW⟩ := starCode_edge_menu
  refine ⟨s, hs, W, fun {_ x y} h u hu ↦ ?_⟩
  obtain ⟨i, hi⟩ := h.displacement
  have hx : ‖starVertex x + u‖ ≤ 1 / 50 := by
    linarith [norm_add_le (starVertex x) u, norm_starVertex_le h.1]
  obtain ⟨w, hw, he, hv⟩ := hW _ hx i _ hi
  exact ⟨w, hw, hv, fun z ↦ by rw [he]; ring⟩

/-- A single length bound works for valid disk words across every edge and all larger
radii. The word may depend on the edge and the common offset. -/
theorem starVertex_edge_bound :
    ∃ B : ℕ, ∀ {k : ℕ} {x y : ℂ}, PenroseEdge k x y → ∀ u : ℂ, ‖u‖ ≤ 1 / 100 →
      ∃ w : List Letter, w.length ≤ B ∧ ∀ r ≥ S, WordValid 5 r w (starVertex x + u)
        (starVertex x + u) ∧ applyWord 5 r w (starVertex x + u) = starVertex y + u := by
  obtain ⟨s, hs, W, hW⟩ := starVertex_edge_menu
  refine ⟨W.sup List.length, fun h u hu ↦ ?_⟩
  obtain ⟨w, hw, hv, he⟩ := hW h u hu
  refine ⟨w, Finset.le_sup (f := List.length) hw, fun r hr ↦ ?_⟩
  have hv' := hv.mono (hs.le.trans hr)
  exact ⟨hv', (IntervalWalk.applyWord_eq_globalWord_of_valid hv').trans (he u)⟩

end TDCSG.Five.Label

end
