/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PhaseSeparationThreshold
public import TDCSG.Walls.PhaseSeparationTen
public import TDCSG.Walls.SyndromeBall
public import TDCSG.Family.SignatureOrbit
import all TDCSG.Family.SignatureOrbit
import all TDCSG.Walls.PhaseSeparation
import all TDCSG.Walls.PhaseSeparationTen

/-!
# Sites distinguished by transported disk tests

Above the universal infinitude threshold for admissible equal orders, each point
of the closed union has a unique signature in the plane. This includes equality
at orders five, seven and ten. At order ten it also holds throughout the active
core from the overlap threshold onward.

Below the threshold at positive radius there is an open ball with a common
syndrome and a common signature.
-/

public section

open Set Metric TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p q : ℂ}

/-- The displacement between equally tested seeds persists at a translation endpoint,
including its final disk tests. -/
private theorem translate_tests (hn : n ≠ 0)
    (h : diskTestSignature n r p = diskTestSignature n r q)
    {y : ℂ} (hy : y ∈ frameEndpoints n r p 1) (c : ℂ)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hm : y ∈ closedBall c r) :
    y + (q - p) ∈ closedBall c r := by
  obtain ⟨g, hg, he⟩ := reachableFrame_agrees_on_signature
    ((mem_frameEndpoints_iff_reachableFrame hn).mp hy)
  have hp : g p = y := by simpa using he p rfl
  have hq : g q = y + (q - p) := by
    rw [he q h.symm]
    dsimp
    ring
  rw [← hq]
  have ht : (⟨g, hg⟩, ⟨c, hc⟩) ∈ diskTestSignature n r p := by
    change g p ∈ closedBall c r
    rwa [hp]
  rw [h] at ht
  exact ht

/-- A dense orbit and a dense strict orbit of the left centre suffice to distinguish
the first seed from every other point of the plane. -/
theorem diskTestSignature_ne_of_dense (hn : n ≠ 0) (hr : 0 < r)
    (hpu : p ∈ closedUnion r) (hp : DenseOrbit n n r p)
    (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hne : p ≠ q) : diskTestSignature n r p ≠ diskTestSignature n r q := by
  intro h
  have hu : IsCompact (closedUnion r) :=
    (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  have hl : leftCenter ∈ closedUnion r := .inl (mem_closedBall_self hr.le)
  refine hne (PhaseSeparation.eq_of_translate hu ⟨_, hl⟩
    ((dense_translations_of_dense_center hn hr (hp hl) hc).trans
      (closure_minimal ?_ (hu.isClosed.preimage (by fun_prop)))))
  intro y hy
  have hy' := ((mem_frameEndpoints_iff_reachableFrame hn).mp hy).eval_mem_orbit
  have hmem : y ∈ closedUnion r := by
    simpa using closure_orbit_subset_closedUnion hpu (subset_closure hy')
  exact hmem.imp (translate_tests hn h hy _ (by simp)) (translate_tests hn h hy _ (by simp))

theorem diskTestSignature_ne_of_superRadius_lt (hn : Admissible n n)
    (hr : superRadius n n < r) (hp : p ∈ closedUnion r) (hne : p ≠ q) :
    diskTestSignature n r p ≠ diskTestSignature n r q :=
  diskTestSignature_ne_of_dense (by linarith [hn.left_le]) (by linarith [two_le_superRadius hn])
    hp ((allDense_of_superRadius_lt hn hr).2 p hp)
    (strict_dense_leftCenter_of_superRadius_lt hn hr) hne

theorem diskTestSignature_ne_five (hr : superRadius 5 5 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) :
    diskTestSignature 5 r p ≠ diskTestSignature 5 r q := by
  rw [superRadius_five_eq_necklaceRadius] at hr
  exact diskTestSignature_ne_of_dense (by decide) (by linarith [two_lt_necklaceRadius_five])
    hp ((allDense_necklaceRadius_five.mono_radius (by decide) (by decide) (by decide)
      two_lt_necklaceRadius_five.le hr).2 p hp) (strict_dense_leftCenter_five hr) hne

theorem diskTestSignature_ne_seven (hr : superRadius 7 7 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) :
    diskTestSignature 7 r p ≠ diskTestSignature 7 r q := by
  rw [superRadius_seven] at hr
  exact diskTestSignature_ne_of_dense (by decide) (by linarith [two_lt_necklaceRadius_seven])
    hp ((allDense_necklaceRadius_seven.mono_radius (by decide) (by decide) (by decide)
      two_lt_necklaceRadius_seven.le hr).2 p hp) (strict_dense_leftCenter_seven hr) hne

/-- At order ten, dense access to the overlap by translations already suffices. -/
theorem diskTestSignature_ne_ten_active (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) (hne : p ≠ q) :
    diskTestSignature 10 r p ≠ diskTestSignature 10 r q := by
  intro h
  have hk : IsCompact (overlap r) := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hz : 0 ∈ overlap r := by
    simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, (one_lt_of_ten hr).le]
  refine hne (PhaseSeparation.eq_of_translate hk ⟨0, hz⟩
    ((dense_overlap_translations_ten hr hp).trans
      (closure_minimal ?_ (hk.isClosed.preimage (by fun_prop)))))
  rintro y ⟨hy, ht⟩
  exact ⟨translate_tests (by decide) h ht _ (by simp) hy.1,
    translate_tests (by decide) h ht _ (by simp) hy.2⟩

theorem diskTestSignature_ne_ten (hr : superRadius 10 10 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) :
    diskTestSignature 10 r p ≠ diskTestSignature 10 r q := by
  rw [superRadius_ten] at hr
  rw [← activeCore_eq_closedUnion (by decide : 3 ≤ 10) (by decide : 3 ≤ 10) hr] at hp
  exact diskTestSignature_ne_ten_active (overlapSuperRadius_ten_le_of_two_le hr) hp hne

variable {A : Set ℂ}

private theorem SyndromeSet.restrict_sites {B : Set ℂ} (hs : SyndromeSet n n r A) (hsub : B ⊆ A) :
    SyndromeSet n n r B :=
  fun g h x hx y hy t ht ↦ hs g h x (hsub hx) y (hsub hy) t (hsub ht)

/-- Each centre can be reached from at most one site of a common syndrome set. -/
private theorem SyndromeSet.subsingleton_hits (hs : SyndromeSet n n r A) (c : ℂ) :
    (A ∩ {x | ∃ g : GG n n r r, g.val x = c}).Subsingleton := by
  rintro x ⟨hx, g, hg⟩ y ⟨hy, h, hh⟩
  exact ((hs g h x hx y hy x hx).mp (hg.trans hh.symm)).1

/-- Away from the centre a disk test detects precisely the points that move.
The common syndrome transfers this motion to the other site. -/
private theorem SyndromeSet.signature_subset (hs : SyndromeSet n n r A) (hn : 1 < n)
    (hp : p ∈ A) (hq : q ∈ A)
    (ha : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ g : GG n n r r, g.val p ≠ c) :
    diskTestSignature n r p ⊆ diskTestSignature n r q := by
  rintro ⟨g, c, hc⟩ hm
  change g.val p ∈ closedBall c r at hm
  change g.val q ∈ closedBall c r
  by_contra hq'
  let s : GG n n r r := ⟨_, diskPerm_mem_GG_of_mem_centers hc⟩
  have he : diskPerm n c r (g.val p) = g.val p :=
    ((hs (s * g) g q hq q hq p hp).mp (diskRotation_of_notMem hq')).2
  rw [diskPerm_apply, diskRotation_of_mem hm, rotation] at he
  apply mul_ne_zero (sub_ne_zero.mpr ((isPrimitiveRoot_factor (by omega : n ≠ 0)).ne_one hn))
    (sub_ne_zero.mpr (ha c hc g))
  unfold Letter.factor
  linear_combination he

/-- There is a common-syndrome ball on which every transported disk test is
constant exactly below the threshold. -/
theorem exists_spinSites_ball_iff (hn : Admissible n n) (hr : 0 < r) :
    (∃ z : ℂ, ∃ δ > 0, ball z δ ⊆ openUnion r ∧ SyndromeSet n n r (ball z δ) ∧
      ∀ p ∈ ball z δ, ∀ q ∈ ball z δ, diskTestSignature n r p = diskTestSignature n r q) ↔
      r < superRadius n n := by
  constructor
  · rintro ⟨z, δ, hδ, hb, hs, -⟩
    exact (exists_syndrome_ball_iff hn hr).mp ⟨z, δ, hδ, hb, hs⟩
  intro ht
  obtain ⟨z, δ, hδ, hb, hs⟩ := (exists_syndrome_ball_iff hn hr).mpr ht
  let bad (c : ℂ) := ball z δ ∩ {x | ∃ g : GG n n r r, g.val x = c}
  have hf : (bad leftCenter ∪ bad rightCenter).Finite :=
    (hs.subsingleton_hits leftCenter).finite.union (hs.subsingleton_hits rightCenter).finite
  obtain ⟨w, hw⟩ := ((infinite_of_mem_nhds z (ball_mem_nhds z hδ)).sdiff hf).nonempty
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter hf.isClosed.isOpen_compl) w hw
  have hsub : ball w ε ⊆ ball z δ := fun _ hx ↦ (he hx).1
  have ha (x : ℂ) (hx : x ∈ ball w ε) (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (g : GG n n r r) (hg : g.val x = c) : False := by
    apply (he hx).2
    rcases hc with rfl | rfl
    · exact .inl ⟨hsub hx, g, hg⟩
    · exact .inr ⟨hsub hx, g, hg⟩
  refine ⟨w, ε, hε, hsub.trans hb, ?_, ?_⟩
  · exact hs.restrict_sites hsub
  · intro x hx y hy
    have hn' : 1 < n := by linarith [hn.left_le]
    exact (hs.signature_subset hn' (hsub hx) (hsub hy) (ha x hx)).antisymm
      (hs.signature_subset hn' (hsub hy) (hsub hx) (ha y hy))

/-- Countably many distinct sites with the same syndrome and the same signature. -/
theorem exists_spinSites_nat (hn : Admissible n n) (hr : 0 < r)
    (hlt : r < superRadius n n) :
    ∃ f : ℕ ↪ ℂ, range f ⊆ closedUnion r ∧ SyndromeSet n n r (range f) ∧
      ∀ i j, diskTestSignature n r (f i) = diskTestSignature n r (f j) := by
  obtain ⟨z, δ, hδ, hb, hs, ht⟩ := (exists_spinSites_ball_iff hn hr).mpr hlt
  let e := (infinite_of_mem_nhds z (ball_mem_nhds z hδ)).natEmbedding
  let f := e.trans (Function.Embedding.subtype _)
  have hsub : range f ⊆ ball z δ := by
    rintro _ ⟨i, rfl⟩
    exact (e i).property
  refine ⟨f, (hsub.trans hb).trans (openUnion_subset_closedUnion r), ?_, ?_⟩
  · exact hs.restrict_sites hsub
  · exact fun i j ↦ ht _ (e i).property _ (e j).property

/-- Arbitrarily large finite alphabets sharing both syndrome and signature. -/
theorem exists_spinSites (hn : Admissible n n) (hr : 0 < r)
    (hlt : r < superRadius n n) (k : ℕ) :
    ∃ f : Fin k ↪ ℂ, range f ⊆ closedUnion r ∧ SyndromeSet n n r (range f) ∧
      ∀ i j, diskTestSignature n r (f i) = diskTestSignature n r (f j) := by
  obtain ⟨f, hf, hs, ht⟩ := exists_spinSites_nat hn hr hlt
  have hsub : range (Fin.valEmbedding.trans f : Fin k ↪ ℂ) ⊆ range f :=
    range_comp_subset_range (Fin.val : Fin k → ℕ) f
  refine ⟨Fin.valEmbedding.trans f, hsub.trans hf, ?_, fun i j ↦ ht i.val j.val⟩
  exact hs.restrict_sites hsub

end TDCSG.Supercritical
