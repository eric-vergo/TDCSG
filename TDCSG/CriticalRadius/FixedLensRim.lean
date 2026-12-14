/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Domains
public import TDCSG.SmallRadii

/-!
# A three-block test for descent into the open overlap

A block is any power of one rotation, started in the closed overlap.
Only the seed and the corners reached by one block need to be tested
for descent by two further blocks.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius.FixedLens

/-- First common radius placing a seed in the closed overlap. -/
noncomputable def entry (p : ℂ) : ℝ := max (dist p leftCenter) (dist p rightCenter)

/-- Seeds with no path into the open overlap at their own entry radius. -/
def rimSeeds (m n : ℕ) : Set ℂ :=
  {p | ∀ q ∈ orbit m n (entry p) (entry p) p, entry p ≤ entry q}

/-- Endpoints of a single block. Both choices are legal from the closed overlap. -/
noncomputable def turns (m n : ℕ) (p : ℂ) : Set ℂ :=
  rotOrbit m leftCenter p ∪ rotOrbit n rightCenter p

/-- The seed and the double-rim corners reached directly from it. -/
noncomputable def anchors (m n : ℕ) (p : ℂ) : Set ℂ :=
  insert p (turns m n p ∩ (sphere leftCenter (entry p) ∩ sphere rightCenter (entry p)))

/-- Test all two-block extensions from each anchor, switching only in the overlap. -/
def RimTest (m n : ℕ) (p : ℂ) : Prop :=
  ∀ b ∈ anchors m n p, ∀ x ∈ turns m n b, x ∈ overlap (entry p) →
    ∀ y ∈ turns m n x, entry p ≤ entry y

variable {m n : ℕ} {p q : ℂ} {r : ℝ}

theorem entry_le_iff : entry p ≤ r ↔ p ∈ overlap r := max_le_iff

theorem mem_overlap_entry (p : ℂ) : p ∈ overlap (entry p) := entry_le_iff.mp le_rfl

/-- A block uses strictly fewer letters than its order, even at a fixed point. -/
theorem mem_rotOrbit_iff {c : ℂ} (hm : 0 < m) :
    q ∈ rotOrbit m c p ↔ ∃ i < m, (rotation m c)^[i] p = q := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i % m, Nat.mod_lt _ hm, ?_⟩
    change (rotation m c)^[i % m] p = (rotation m c)^[i] p
    conv_rhs => rw [← Nat.mod_add_div i m]
    rw [Function.iterate_add_apply, Function.iterate_mul, iterate_rotation_self hm.ne',
      Function.iterate_id]
    rfl
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩

private theorem chain {c x : ℂ} (hx : x ∈ rotOrbit m c p) (hq : q ∈ rotOrbit m c x) :
    q ∈ rotOrbit m c p := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hq
  exact ⟨j + i, Function.iterate_add_apply _ _ _ _⟩

private theorem reflect {c : ℂ} (hm : 0 < m) (hc : conj c = c)
    (hq : q ∈ rotOrbit m c p) : conj q ∈ rotOrbit m c (conj p) := by
  obtain ⟨i, hi, rfl⟩ := (mem_rotOrbit_iff hm).mp hq
  have he : (rotation m c)^[i] (conj ((rotation m c)^[i] p)) = conj p := by
    rw [iterate_rotation, iterate_rotation, map_add, hc, add_sub_cancel_left, map_mul,
      ← mul_assoc, mul_conj', norm_pow, norm_exp_rotationAngle, one_pow, ofReal_one,
      one_pow, one_mul, map_sub, hc, add_sub_cancel]
  refine ⟨m - i, ?_⟩
  dsimp only
  conv_lhs => rw [← he]
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, iterate_rotation_self hm.ne']
  rfl

private theorem reflect_turn (hm : 0 < m) (hn : 0 < n) (hq : q ∈ turns m n p) :
    conj q ∈ turns m n (conj p) := by
  rcases hq with hq | hq
  · exact Or.inl (reflect hm (by simp [leftCenter]) hq)
  · exact Or.inr (reflect hn (by simp [rightCenter]) hq)

private theorem entry_conj (p : ℂ) : entry (conj p) = entry p := by
  simp [entry, dist_conj_comm, leftCenter, rightCenter]

private theorem two_circles (hl : dist q leftCenter = dist p leftCenter)
    (hr : dist q rightCenter = dist p rightCenter) : q = p ∨ q = conj p := by
  have ha := congrArg (fun x : ℝ ↦ x ^ 2) hl
  have hb := congrArg (fun x : ℝ ↦ x ^ 2) hr
  simp only [dist_sq_eq_re_im, leftCenter, rightCenter, neg_re, neg_im, one_re, one_im] at ha hb
  have hre : q.re = p.re := by linarith
  rw [hre] at ha
  have him : q.im ^ 2 = p.im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
  · exact .inl (Complex.ext hre h)
  · exact .inr (Complex.ext hre h)

private theorem turn_mem_orbit {x : ℂ} (hx : x ∈ orbit m n r r p) (hx' : x ∈ overlap r)
    (hq : q ∈ turns m n x) : q ∈ orbit m n r r p := by
  rcases hq with (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have h : MapsTo (diskRotation m leftCenter r) (orbit m n r r p) (orbit m n r r p) :=
      fun _ hy ↦ apply_mem_orbit (permA_mem_GG _ _ _ _) hy
    dsimp only
    rw [← iterate_diskRotation_of_mem hx'.1]
    exact h.iterate i hx
  · have h : MapsTo (diskRotation n rightCenter r) (orbit m n r r p) (orbit m n r r p) :=
      fun _ hy ↦ apply_mem_orbit (permB_mem_GG _ _ _ _) hy
    dsimp only
    rw [← iterate_diskRotation_of_mem hx'.2]
    exact h.iterate i hx

theorem rimTest_of_mem (hp : p ∈ rimSeeds m n) : RimTest m n p := by
  intro b hb x hx hxo y hy
  have hb' : b ∈ orbit m n (entry p) (entry p) p ∧ b ∈ overlap (entry p) := by
    rcases hb with rfl | ⟨ht, hl, hr⟩
    · exact ⟨mem_orbit_self _ _ _ _ _, mem_overlap_entry _⟩
    · exact ⟨turn_mem_orbit (mem_orbit_self _ _ _ _ _) (mem_overlap_entry _) ht,
        (mem_sphere.mp hl).le, (mem_sphere.mp hr).le⟩
  exact hp y (turn_mem_orbit (turn_mem_orbit hb'.1 hb'.2 hx) hxo hy)

/-- Allow reflected anchors in the invariant set, without assuming the seed
can reach its reflection. -/
private def bases (m n : ℕ) (p : ℂ) : Set ℂ :=
  {b | b ∈ anchors m n p ∨ conj b ∈ anchors m n p}

private def sites (m n : ℕ) (p : ℂ) : Set ℂ :=
  {x | x ∈ overlap (entry p) ∧ ∃ b ∈ bases m n p,
    (dist b leftCenter = entry p ∧ x ∈ rotOrbit m leftCenter b) ∨
    (dist b rightCenter = entry p ∧ x ∈ rotOrbit n rightCenter b)}

private theorem finite_turns (m n : ℕ) (p : ℂ) : (turns m n p).Finite :=
  (finite_rotOrbit ..).union (finite_rotOrbit ..)

private theorem finite_sites (m n : ℕ) (p : ℂ) : (sites m n p).Finite := by
  have ha : (anchors m n p).Finite := ((finite_turns m n p).inter_of_left _).insert _
  have hb : (bases m n p).Finite := by
    refine (ha.union (ha.image (conj : ℂ → ℂ))).subset ?_
    rintro b (h | h)
    · exact .inl h
    · exact .inr ⟨_, h, starRingEnd_self_apply _⟩
  refine (hb.biUnion fun b _ ↦ finite_turns m n b).subset ?_
  rintro x ⟨-, b, hb, hx⟩
  exact mem_iUnion₂.mpr ⟨b, hb, hx.imp And.right And.right⟩

private theorem base_conj {b : ℂ} (hb : b ∈ bases m n p) : conj b ∈ bases m n p := by
  simp only [bases, mem_ofPred_eq, starRingEnd_self_apply] at hb ⊢
  exact hb.symm

private theorem site_conj (hm : 0 < m) (hn : 0 < n) (hq : q ∈ sites m n p) :
    conj q ∈ sites m n p := by
  obtain ⟨ho, b, hb, h⟩ := hq
  refine ⟨entry_le_iff.mp (by rw [entry_conj]; exact entry_le_iff.mpr ho), conj b,
    base_conj hb, ?_⟩
  rcases h with ⟨hd, ht⟩ | ⟨hd, ht⟩
  · exact .inl ⟨by simpa [dist_conj_comm, leftCenter] using hd,
      reflect hm (by simp [leftCenter]) ht⟩
  · exact .inr ⟨by simpa [dist_conj_comm, rightCenter] using hd,
      reflect hn (by simp [rightCenter]) ht⟩

private theorem site_test (hm : 0 < m) (hn : 0 < n) (h : RimTest m n p)
    (hq : q ∈ sites m n p) {y : ℂ} (hy : y ∈ turns m n q) : entry p ≤ entry y := by
  obtain ⟨ho, b, hb, ht⟩ := hq
  have hq' : q ∈ turns m n b := ht.imp And.right And.right
  rcases hb with hb | hb
  · exact h b hb q hq' ho y hy
  · rw [← entry_conj y]
    exact h _ hb _ (reflect_turn hm hn hq')
      (entry_le_iff.mp (by rw [entry_conj]; exact entry_le_iff.mpr ho)) _ (reflect_turn hm hn hy)

/-- Once either corner is reached, both are available as reflected anchors. -/
private theorem corner_base (hm : 0 < m) (hn : 0 < n) (hq : q ∈ sites m n p)
    (hl : dist q leftCenter = entry p) (hr : dist q rightCenter = entry p) :
    q ∈ bases m n p := by
  have aux {b x : ℂ} (hb : b ∈ anchors m n p) (ht : x ∈ turns m n b)
      (hxl : dist x leftCenter = entry p) (hxr : dist x rightCenter = entry p) :
      x ∈ bases m n p := by
    rcases hb with rfl | ⟨htb, hbl, hbr⟩
    · exact .inl (.inr ⟨ht, hxl, hxr⟩)
    have hb' : b ∈ bases m n p := .inl (.inr ⟨htb, hbl, hbr⟩)
    rcases two_circles (hxl.trans (mem_sphere.mp hbl).symm)
        (hxr.trans (mem_sphere.mp hbr).symm) with rfl | rfl
    · exact hb'
    · exact base_conj hb'
  obtain ⟨-, b, hb, ht⟩ := hq
  have hq' : q ∈ turns m n b := ht.imp And.right And.right
  rcases hb with hb | hb
  · exact aux hb hq' hl hr
  · have h := aux hb (reflect_turn hm hn hq') (by simpa [dist_conj_comm, leftCenter] using hl)
      (by simpa [dist_conj_comm, rightCenter] using hr)
    simpa using base_conj h

private theorem site_entry (hq : q ∈ sites m n p) : entry q = entry p := by
  refine le_antisymm (entry_le_iff.mpr hq.1) ?_
  obtain ⟨-, b, -, ⟨hd, ht⟩ | ⟨hd, ht⟩⟩ := hq
  · exact ((dist_of_mem_rotOrbit ht).trans hd).symm.trans_le (le_max_left ..)
  · exact ((dist_of_mem_rotOrbit ht).trans hd).symm.trans_le (le_max_right ..)

private theorem site_turn (hm : 0 < m) (hn : 0 < n) (h : RimTest m n p)
    (hq : q ∈ sites m n p) {y : ℂ} (hy : y ∈ turns m n q) (ho : y ∈ overlap (entry p)) :
    y ∈ sites m n p := by
  have hq' : max (dist q leftCenter) (dist q rightCenter) = entry p := site_entry hq
  have hy' : max (dist y leftCenter) (dist y rightCenter) = entry p :=
    (entry_le_iff.mpr ho).antisymm (site_test hm hn h hq hy)
  have he (hl : dist y leftCenter = dist q leftCenter)
      (hr : dist y rightCenter = dist q rightCenter) : y ∈ sites m n p := by
    rcases two_circles hl hr with rfl | rfl
    · exact hq
    · exact site_conj hm hn hq
  have hc := corner_base hm hn hq
  obtain ⟨-, b, hb, ht⟩ := hq
  rcases hy with hy | hy
  · have hd := dist_of_mem_rotOrbit hy
    by_cases hl : dist q leftCenter = entry p
    · rcases ht with ⟨hb', hq⟩ | ⟨hb', hq⟩
      · exact ⟨ho, b, hb, .inl ⟨hb', chain hq hy⟩⟩
      · exact ⟨ho, q, hc hl ((dist_of_mem_rotOrbit hq).trans hb'), .inl ⟨hl, hy⟩⟩
    rw [hd] at hy'
    exact he hd (by grind)
  · have hd := dist_of_mem_rotOrbit hy
    by_cases hr : dist q rightCenter = entry p
    · rcases ht with ⟨hb', hq⟩ | ⟨hb', hq⟩
      · exact ⟨ho, q, hc ((dist_of_mem_rotOrbit hq).trans hb') hr, .inr ⟨hr, hy⟩⟩
      · exact ⟨ho, b, hb, .inr ⟨hb', chain hq hy⟩⟩
    rw [hd] at hy'
    exact he (by grind) hd

private theorem trap (hm : 0 < m) (hn : 0 < n) (h : RimTest m n p) :
    (orbit m n (entry p) (entry p) p).Finite ∧ p ∈ rimSeeds m n := by
  let S := ⋃ x ∈ sites m n p, turns m n x
  have hs : S.Finite := (finite_sites m n p).biUnion fun x _ ↦ finite_turns _ _ x
  have hp : p ∈ sites m n p := by
    refine ⟨mem_overlap_entry _, p, .inl (.inl rfl), ?_⟩
    rcases max_choice (dist p leftCenter) (dist p rightCenter) with e | e
    · exact .inl ⟨e.symm, mem_rotOrbit_self ..⟩
    · exact .inr ⟨e.symm, mem_rotOrbit_self ..⟩
  have hsub : orbit m n (entry p) (entry p) p ⊆ S := by
    refine orbit_subset (mem_iUnion₂.mpr ⟨p, hp, Or.inl (mem_rotOrbit_self ..)⟩)
      (diskPerm_mem_preserving_of_finite hs ?_) (diskPerm_mem_preserving_of_finite hs ?_)
    · intro y hy hyl
      obtain ⟨x, hx, ht⟩ := mem_iUnion₂.mp hy
      apply mem_iUnion₂.mpr
      rcases ht with ht | ht
      · exact ⟨x, hx, Or.inl (rotation_mem_rotOrbit ht)⟩
      have hyr := (dist_of_mem_rotOrbit ht).trans_le (mem_closedBall.mp hx.1.2)
      exact ⟨y, site_turn hm hn h hx (.inr ht) ⟨hyl, hyr⟩,
        Or.inl (rotation_mem_rotOrbit (mem_rotOrbit_self ..))⟩
    · intro y hy hyr
      obtain ⟨x, hx, ht⟩ := mem_iUnion₂.mp hy
      apply mem_iUnion₂.mpr
      rcases ht with ht | ht
      · have hyl := (dist_of_mem_rotOrbit ht).trans_le (mem_closedBall.mp hx.1.1)
        exact ⟨y, site_turn hm hn h hx (.inl ht) ⟨hyl, hyr⟩,
          Or.inr (rotation_mem_rotOrbit (mem_rotOrbit_self ..))⟩
      · exact ⟨x, hx, Or.inr (rotation_mem_rotOrbit ht)⟩
  refine ⟨hs.subset hsub, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, ht⟩ := mem_iUnion₂.mp (hsub hy)
  exact site_test hm hn h hx ht

/-- Three blocks suffice to detect any entry into the open overlap.
The first block may be taken trivial unless it reaches a double-rim corner. -/
theorem mem_rimSeeds_iff (hm : 0 < m) (hn : 0 < n) :
    p ∈ rimSeeds m n ↔ RimTest m n p :=
  ⟨rimTest_of_mem, fun h ↦ (trap hm hn h).2⟩

/-- A seed passing the test has finite orbit at its entry radius. -/
theorem finite_orbit_entry (hm : 0 < m) (hn : 0 < n) (hp : p ∈ rimSeeds m n) :
    (orbit m n (entry p) (entry p) p).Finite :=
  (trap hm hn (rimTest_of_mem hp)).1

end TDCSG.CriticalRadius.FixedLens
