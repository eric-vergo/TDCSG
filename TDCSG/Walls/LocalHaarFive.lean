/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MeasureTransport
public import TDCSG.Walls.LocalHaarBoundary
import TDCSG.Supercritical.Obstructions
import TDCSG.Supercritical.FiveExact

/-!
# Invariant mass in the fivefold disk union

At and above `necklaceRadius 5`, every finite invariant measure carried by
`closedUnion r` is a scalar multiple of area there. The scalar is the total
mass divided by the area of the union. In particular no invariant mass can
concentrate on the exposed arcs of either circle.
-/

@[expose] public section

open Set Metric MeasureTheory TDCSG.Supercritical

namespace TDCSG.Five

/-- The union is compact for every radius, including the empty case. -/
theorem isCompact_closedUnion (r : ℝ) : IsCompact (closedUnion r) :=
  (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)

private theorem open_openUnion (r : ℝ) : IsOpen (openUnion r) :=
  isOpen_ball.union isOpen_ball

/-- The union has positive area at every positive radius. -/
theorem volume_closedUnion_pos {r : ℝ} (hr : 0 < r) : 0 < volume (closedUnion r) :=
  ((open_openUnion r).measure_pos volume (openUnion_nonempty hr)).trans_le
    (measure_mono (openUnion_subset_closedUnion r))

/-- The area of the two closed disks is finite. -/
theorem volume_closedUnion_ne_top (r : ℝ) : volume (closedUnion r) ≠ ⊤ :=
  (isCompact_closedUnion r).measure_lt_top.ne

/-- Passing to the open disks discards only subsets of the two circles. -/
theorem volume_closedUnion_sdiff_openUnion (r : ℝ) :
    volume (closedUnion r \ openUnion r) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (Measure.addHaar_sphere volume leftCenter r)
    (Measure.addHaar_sphere volume rightCenter r))
  rw [← closedBall_sdiff_ball, ← closedBall_sdiff_ball]
  rintro x ⟨hx | hx, hn⟩
  · exact .inl ⟨hx, fun h ↦ hn (.inl h)⟩
  · exact .inr ⟨hx, fun h ↦ hn (.inr h)⟩

/-- At and above the fivefold necklace radius, every finite invariant measure
carried by the two closed disks is proportional to area on their union. -/
theorem DiskInvariant.eq_smul_volume {r : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h : DiskInvariant r μ) (hr : necklaceRadius 5 ≤ r) (hs : μ (closedUnion r)ᶜ = 0) :
    μ = (μ univ / volume (closedUnion r)) • volume.restrict (closedUnion r) := by
  have hpos : 0 < r := lt_trans (by norm_num) (two_lt_necklaceRadius_five.trans_le hr)
  exact localHaar_closed (isCompact_closedUnion r) (open_openUnion r) (openUnion_nonempty hpos)
    (openUnion_subset_closedUnion r) (volume_closedUnion_sdiff_openUnion r) hs
    dense_wordTranslations (fun _ ht _ ↦ h.measure_translate hr ht)

end TDCSG.Five
