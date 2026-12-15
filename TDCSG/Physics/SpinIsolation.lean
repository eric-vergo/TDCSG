/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Physics.SpinWrapEven

/-!
# Clearance and block cost for common spin-preserving corrections

An alternating half-turn suffix reverses displacements. One short translation word and its
literal inverse then supply both compensations and give an uncompensated control.
-/

@[expose] public noncomputable section

open Equiv Metric Set
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t e : ℝ} {x y a d : ℂ} {s u p w : Word}

/-- Every block stays at least `e` away from its test rim. Tests use the actual plane action
of the blocks already applied, including blocks that miss. -/
def Clearance (m n : ℕ) (r e : ℝ) : Word → ℂ → Prop
  | [], _ => True
  | (b, _) :: w, z => Clearance m n r e w z ∧
      e ≤ |dist ((eval m n r w).1 z) (center b) - r|

/-- The access word, the conditional left turn and the common return suffix. -/
def approach (s u : Word) : Word := s ++ [(false, 1)] ++ u

/-- Run the approach, shift by `-d`, undo the approach and shift by `-d` again.
The control uses the same `d` word forwards for the middle shift. -/
def correctionWord (compensated : Bool) (s u p : Word) : Word :=
  undo p ++ (undo (approach s u) ++ ((if compensated then undo p else p) ++ approach s u))

/-- An active translation spelling with trivial frame transport at its test radius. -/
def TranslationSpelling (m n : ℕ) (t : ℝ) (p : Word) (d : ℂ) : Prop :=
  Active m n t p 0 ∧ character m n (turns p) = 1 ∧ ∀ z, point m n p z = z + d

private theorem plane_of_frame {v v' : SpinFiber}
    (h : (eval m n r w).2 (frame x v) = frame y v') : (eval m n r w).1 x = y := by
  have h' := congrArg Prod.fst h
  rwa [eval_fst] at h'

private theorem idle_frame {b : Bool} (hr : 0 ≤ r) (h : r < dist x (center b))
    (k : ℤ) (v : SpinFiber) : (gate m n r b ^ k).2 (frame x v) = frame x v := by
  rw [gate_zpow_snd]
  apply Perm.zpow_apply_eq_self_of_apply_eq_self
  have hnot : x ∉ closedBall (center b) r := mem_closedBall.not.mpr h.not_ge
  simp only [gate, frame, spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr]
  rw [diskPerm_apply, diskRotation_of_notMem hnot,
    spinMatrix_of_notMem (by rwa [norm_encode_sq _ hr]), Matrix.one_mulVec]

private theorem block_dist (hr : 0 < r) (b : Bool) (k : ℤ) (z : ℂ) :
    dist ((gate m n r b ^ k).1 z) (center b) = dist z (center b) := by
  by_cases h : dist z (center b) ≤ r
  · rw [show (gate m n r b ^ k).1 z = rot m n b k z from
      plane_of_frame (w := [(b, k)]) (by simpa only [eval_single] using power hr h k 0)]
    exact rot_dist b k z
  · rw [show (gate m n r b ^ k).1 z = z from
      plane_of_frame (w := [(b, k)])
        (by simpa only [eval_single] using idle_frame hr.le (lt_of_not_ge h) k 0)]

/-- Concatenation keeps the smaller clearance of its two stages. -/
theorem Clearance.append {v : Word} (h : Clearance m n r e v ((eval m n r w).1 x))
    (g : Clearance m n r e w x) : Clearance m n r e (v ++ w) x := by
  induction v with
  | nil => exact g
  | cons b v ih =>
    obtain ⟨b, k⟩ := b
    refine ⟨ih h.1, ?_⟩
    change e ≤ |dist ((eval m n r (v ++ w)).1 x) (center b) - r|
    rw [eval_append, Prod.fst_mul, Perm.mul_apply]
    exact h.2

/-- Reversing a word has the same clearance when started at its endpoint. -/
theorem Clearance.reverse (hr : 0 < r) (h : Clearance m n r e w x) :
    Clearance m n r e (undo w) ((eval m n r w).1 x) := by
  induction w with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    rw [show undo ((b, k) :: w) = undo w ++ [(b, -k)] by simp [undo]]
    apply Clearance.append
    · simpa only [eval_single, zpow_neg, Prod.fst_inv, eval, Prod.fst_mul, Perm.mul_apply,
        Prod.fst_one, Perm.one_apply, Perm.inv_def, Equiv.symm_apply_apply] using ih h.1
    · change True ∧ e ≤ |dist ((gate m n r b ^ k).1 ((eval m n r w).1 x)) (center b) - r|
      exact ⟨trivial, by rw [block_dist hr]; exact h.2⟩

/-- A strictly active spelling guarantees the same margin for every actual block test. -/
theorem clearance_of_active (hr : 0 < r) (ht : t ≤ r) (he : e ≤ r - t)
    (h : Active m n t w x) : Clearance m n r e w x := by
  induction w with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    refine ⟨ih h.1, ?_⟩
    have hbase := plane_of_frame (h.1.eval_frame hr ht 0)
    rw [hbase, abs_of_nonpos (by linarith [h.2] : dist (point m n w x) (center b) - r ≤ 0)]
    linarith [h.2]

/-- The compiler counts every signed block, including the two compensating shifts. -/
theorem correctionWord_length (c : Bool) (s u p : Word) :
    (correctionWord c s u p).length = 2 * (s.length + 1 + u.length + p.length) := by
  cases c <;> simp [correctionWord, approach, undo] <;> omega

/-- Decreasing a clearance threshold preserves the certificate. -/
theorem Clearance.mono {e' : ℝ} (h : Clearance m n r e w x) (he : e' ≤ e) :
    Clearance m n r e' w x := by
  induction w with
  | nil => trivial
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    exact ⟨ih h.1, he.trans h.2⟩

/-- All block tests have positive clearance from their rims. -/
def StrictClear (m n : ℕ) (r : ℝ) (w : Word) (x : ℂ) : Prop :=
  ∃ e > 0, Clearance m n r e w x

/-- Two successive words leave every test strictly on its indicated side. -/
theorem StrictClear.append {v : Word} (hv : StrictClear m n r v ((eval m n r w).1 x))
    (hw : StrictClear m n r w x) : StrictClear m n r (v ++ w) x := by
  obtain ⟨c, hc, hv⟩ := hv
  obtain ⟨b, hb, hw⟩ := hw
  exact ⟨min c b, lt_min hc hb,
    (hv.mono (min_le_left _ _)).append (hw.mono (min_le_right _ _))⟩

/-- Literal inversion preserves strict clearance. -/
theorem StrictClear.reverse (hr : 0 < r) (h : StrictClear m n r w x) :
    StrictClear m n r (undo w) ((eval m n r w).1 x) := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.reverse hr⟩

/-- The individual block margins have a common positive lower bound on a finite register. -/
theorem strictClear_finite {F : Set ℂ} (hF : F.Finite)
    (h : ∀ z ∈ F, StrictClear m n r w z) : ∃ e > 0, ∀ z ∈ F, Clearance m n r e w z := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert z F _ _ ih =>
    obtain ⟨e, he, hz⟩ := h z (mem_insert _ _)
    obtain ⟨e', he', hF⟩ := ih fun y hy ↦ h y (mem_insert_of_mem _ hy)
    refine ⟨min e e', lt_min he he', ?_⟩
    rintro y (rfl | hy)
    · exact hz.mono (min_le_left _ _)
    · exact (hF y hy).mono (min_le_right _ _)

/-- A compatible translation can be replaced by a spelling at the chosen test radius. -/
theorem translationSpelling_exists (hm : 3 ≤ m) (hn : 3 ≤ n) (ht : 25 ≤ t)
    (hd : d ∈ translations m n) (hc : d ∈ closedUnion t) :
    ∃ p : Word, TranslationSpelling m n t p d := by
  obtain ⟨w, hw, hwp⟩ := hd
  have hz : (0 : ℂ) ∈ closedUnion t := Or.inl (mem_closedBall.mpr (by
    norm_num [dist_eq_norm, leftCenter]; linarith))
  obtain ⟨p, hp, hturns, hpoint, _⟩ := signed_closed (w := w) hm hn ht hz (by simpa [hwp] using hc)
  exact ⟨p, hp, by rw [hturns, hw], by rw [hpoint]; exact hwp⟩

private theorem strict_of_active (hr : 0 < r) (h : Active m n t w x) (ht : t < r) :
    StrictClear m n r w x := ⟨r - t, sub_pos.mpr ht, clearance_of_active hr ht.le le_rfl h⟩

private theorem TranslationSpelling.run (hp : TranslationSpelling m n t p d)
    (hr : 0 < r) (hx : ‖x‖ < r - t) :
    StrictClear m n r p x ∧ ∀ v, (eval m n r p).2 (frame x v) = frame (x + d) v := by
  have h := hp.1.shift x
  rw [dist_zero_right] at h
  have ht : t + ‖x‖ < r := by linarith
  exact ⟨strict_of_active hr h ht, fun v ↦ by
    rw [h.eval_frame hr ht.le, hp.2.1, scale_one, hp.2.2]⟩

private theorem TranslationSpelling.undo_run (hp : TranslationSpelling m n t p d)
    (hr : 0 < r) (hx : ‖x - d‖ < r - t) :
    StrictClear m n r (undo p) x ∧ ∀ v, (eval m n r (undo p)).2 (frame x v) = frame (x - d) v := by
  obtain ⟨hc, h⟩ := hp.run hr hx
  have h' (v : SpinFiber) : (eval m n r p).2 (frame (x - d) v) = frame x v := by
    simpa only [sub_add_cancel] using h v
  refine ⟨plane_of_frame (h' 0) ▸ hc.reverse hr, fun v ↦ ?_⟩
  rw [eval_undo, Prod.snd_inv, Perm.inv_eq_iff_eq, h']

private def entry (m n : ℕ) (b : Bool) (z : ℂ) : ℂ :=
  if b then rot m n false 1 z else z

private def out (m n : ℕ) (s : Word) (b : Bool) (z : ℂ) : ℂ :=
  point m n s (entry m n b z)

private theorem entry_add (b : Bool) (z d : ℂ) :
    entry m n b (z + gain m b * d) = entry m n b z + d := by
  cases b
  · simp [entry, gain]
  · simp only [entry, gain, rot, order, Bool.false_eq_true, ite_true, ite_false, zpow_one]
    field_simp [root_ne m]
    ring

private theorem out_add (b : Bool) (z d : ℂ) :
    out m n s b (z + gain m b * d) = out m n s b z + slope m n s * d := by
  unfold out
  rw [entry_add]
  have h := point_sub (m := m) (n := n) s (entry m n b z + d) (entry m n b z)
  rw [add_sub_cancel_left] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem approach_run {b : Bool} (hr : 0 < r)
    (hu : TranslationSpelling m n t u a) (hx : x ∈ branch m n r t s a b) :
    StrictClear m n r (approach s u) x ∧ ‖out m n s b (x + a)‖ < r - 25 ∧
      ∀ v, (eval m n r (approach s u)).2 (frame x v) =
        frame (out m n s b (x + a))
          (scale (character m n (turns s)) (if b then scale (halfPhase m) v else v)) := by
  obtain ⟨hu', hau⟩ := hu.run hr hx.1
  have hs : entry m n b (x + a) ∈ room m n r s := by
    cases b
    · exact hx.2.1.1
    · exact hx.2.1.2
  obtain ⟨⟨t', ht', hs⟩, hnorm⟩ := hs
  have hk (v : SpinFiber) : (eval m n r [(false, 1)]).2 (frame (x + a) v) =
      frame (entry m n b (x + a)) (if b then scale (halfPhase m) v else v) := by
    rw [eval_single]
    cases b
    · exact idle_frame hr.le hx.2.2 1 v
    · simpa only [entry, ite_true, order, Bool.false_eq_true, ite_false, zpow_one] using
        power (m := m) (n := n) (b := false) hr (le_of_lt hx.2.2) 1 v
  have hc : StrictClear m n r [(false, 1)] (x + a) := by
    refine ⟨|dist (x + a) leftCenter - r|, abs_pos.mpr ?_, ⟨trivial, le_rfl⟩⟩
    cases b
    · exact sub_ne_zero.mpr (ne_of_gt hx.2.2)
    · exact sub_ne_zero.mpr (ne_of_lt hx.2.2)
  refine ⟨?_, hnorm, fun v ↦ ?_⟩
  · unfold approach
    apply StrictClear.append _ hu'
    rw [plane_of_frame (hau 0)]
    apply StrictClear.append _ hc
    rw [plane_of_frame (hk 0)]
    exact strict_of_active hr hs ht'
  · rw [approach, eval_append, eval_append, Prod.snd_mul, Perm.mul_apply, hau,
      Prod.snd_mul, Perm.mul_apply, hk, hs.eval_frame hr ht'.le]
    rfl

/-- Evaluate the compensated word and its uncompensated control on the same strict branch.
Both runs preserve the spinor in moving coordinates and certify all actual block tests. -/
theorem correctionWord_run {b c : Bool} (hr : 0 < r)
    (hs : slope m n s = -1) (hu : TranslationSpelling m n t u a)
    (hp : TranslationSpelling m n 25 p d) (hx : x ∈ branch m n r t s a b)
    (hy : x + gain m b * (if c then d else -d) ∈ branch m n r t s a b)
    (hf : ‖x + gain m b * (if c then d else -d) - d‖ < r - 25) :
    StrictClear m n r (correctionWord c s u p) x ∧
      ∀ v, (eval m n r (correctionWord c s u p)).2 (frame x v) =
        frame (x + gain m b * (if c then d else -d) - d) v := by
  let δ := if c then d else -d
  let y := x + gain m b * δ
  let z := out m n s b (x + a)
  let z' := out m n s b (y + a)
  let g := approach s u
  let k := if c then undo p else p
  obtain ⟨hg, hz, h⟩ := approach_run hr hu hx
  obtain ⟨hg', hz', h'⟩ := approach_run hr hu hy
  have hd : z' = z - δ := by
    change out m n s b (x + gain m b * δ + a) = _
    rw [show x + gain m b * δ + a = x + a + gain m b * δ by ring, out_add, hs, neg_one_mul]
    exact (sub_eq_add_neg z δ).symm
  have hk : StrictClear m n r k z ∧ ∀ v, (eval m n r k).2 (frame z v) = frame z' v := by
    cases c
    · have he : z' = z + d := by simpa [δ] using hd
      simpa only [k, Bool.false_eq_true, ite_false, he] using hp.run hr hz
    · have he : z' = z - d := by simpa [δ] using hd
      simpa only [k, ite_true, he] using hp.undo_run hr (he ▸ hz')
  have hq := hp.undo_run hr (x := y) hf
  have hkg : ∀ v, (eval m n r (k ++ g)).2 (frame x v) =
      frame z' (scale (character m n (turns s)) (if b then scale (halfPhase m) v else v)) := by
    intro v
    rw [eval_append, Prod.snd_mul, Perm.mul_apply, h, hk.2]
  have hkg' : ∀ v, (eval m n r (undo g ++ (k ++ g))).2 (frame x v) = frame y v := by
    intro v
    rw [eval_append, Prod.snd_mul, Perm.mul_apply, hkg, ← h' v,
      eval_undo, Prod.snd_inv, Perm.inv_def, Equiv.symm_apply_apply]
  refine ⟨?_, fun v ↦ ?_⟩
  · change StrictClear m n r (undo p ++ (undo g ++ (k ++ g))) x
    apply StrictClear.append _ (StrictClear.append _ (StrictClear.append _ hg))
    · rw [plane_of_frame (hkg' 0)]
      exact hq.1
    · rw [plane_of_frame (hkg 0), ← (show (eval m n r g).1 y = z' from plane_of_frame (h' 0))]
      exact hg'.reverse hr
    · rw [plane_of_frame (h 0)]
      exact hk.1
  · change (eval m n r (undo p ++ (undo g ++ (k ++ g)))).2 (frame x v) = _
    rw [eval_append, Prod.snd_mul, Perm.mul_apply, hkg', hq.2]

/-- The compensated miss fixes the entire fibre; the uncompensated miss drifts by `-2d`.
The control only needs the strict branch along its own reversed perturbation. -/
theorem correctionWord_idle_drift (hr : 0 < r) (hs : slope m n s = -1)
    (hu : TranslationSpelling m n t u a) (hp : TranslationSpelling m n 25 p d)
    (hx : x ∈ branch m n r t s a false) (hy : x - d ∈ branch m n r t s a false)
    (hf : ‖x - 2 * d‖ < r - 25) :
    StrictClear m n r (correctionWord false s u p) x ∧
      ∀ v, (eval m n r (correctionWord false s u p)).2 (frame x v) =
        frame (x - 2 * d) v := by
  have he : x + gain m false * (if false then d else -d) = x - d := by simp [gain, sub_eq_add_neg]
  have he' : x - d - d = x - 2 * d := by ring
  obtain ⟨hc, h⟩ := correctionWord_run hr hs hu hp hx (he.symm ▸ hy) (by rwa [he, he'])
  refine ⟨hc, fun v ↦ ?_⟩
  rw [h, he, he']

/-- Compose opposite placements. The active site moves by a prescribed correction,
while every site with matching branch decisions retains its whole fibre. -/
theorem isolateWord_run {a' : ℂ} {u' : Word} {F : Set ℂ} (hr : 0 < r) (ht : 25 ≤ t)
    (hs : slope m n s = -1) (hu : TranslationSpelling m n t u a)
    (hu' : TranslationSpelling m n t u' a') (hp : TranslationSpelling m n 25 p d)
    (hx : x ∈ branch m n r t s a true)
    (hx' : x + gain m true * d ∈ branch m n r t s a true ∩ branch m n r t s a' false)
    (hy : x + gain m true * d - d ∈ branch m n r t s a' false)
    (hF : ∀ z ∈ F, ∃ b, z ∈ branch m n r t s a b ∩ branch m n r t s a' b ∧
      z + gain m b * d ∈ branch m n r t s a b ∩ branch m n r t s a' b ∧
      ‖z + gain m b * d - d‖ < r - 25) :
    ∃ w : Word, w.length = 4 * (s.length + 1 + p.length) + 2 * (u.length + u'.length) ∧
      StrictClear m n r w x ∧
      (∀ v, (eval m n r w).2 (frame x v) = frame (x + gain m true * d - d) v) ∧
      ∀ z ∈ F, StrictClear m n r w z ∧ ∀ v, (eval m n r w).2 (frame z v) = frame z v := by
  let w := correctionWord true s u p
  let w' := correctionWord true s u' p
  have combine {z z' y : ℂ} (hc : StrictClear m n r w z) (hc' : StrictClear m n r w' z')
      (h : ∀ v, (eval m n r w).2 (frame z v) = frame y v)
      (h' : ∀ v, (eval m n r w').2 (frame z' v) = frame y v) :
      StrictClear m n r (undo w' ++ w) z ∧
        ∀ v, (eval m n r (undo w' ++ w)).2 (frame z v) = frame z' v := by
    refine ⟨StrictClear.append ?_ hc, fun v ↦ ?_⟩
    · rw [plane_of_frame (h 0), ← plane_of_frame (h' 0)]
      exact hc'.reverse hr
    · rw [eval_append, eval_undo, Prod.snd_mul, Prod.snd_inv, Perm.mul_apply,
        h, ← h' v, Perm.inv_def, Equiv.symm_apply_apply]
  have hnorm : ‖x + gain m true * d - d‖ < r - 25 := by linarith [hy.1]
  obtain ⟨hc, h⟩ := correctionWord_run (c := true) hr hs hu hp hx hx'.1 hnorm
  have he : x + gain m true * d - d + gain m false * d = x + gain m true * d := by
    simp [gain]
  have he' : x + gain m true * d - d + gain m false * d - d = x + gain m true * d - d := by
    rw [he]
  obtain ⟨hc', h'⟩ := correctionWord_run (c := true) hr hs hu' hp hy
    (by simpa only [ite_true, he] using hx'.2) (by simpa only [ite_true, he'] using hnorm)
  obtain ⟨hc'', h''⟩ := combine hc hc' (by simpa only [ite_true] using h)
    (by simpa only [ite_true, he'] using h')
  refine ⟨undo w' ++ w, ?_, hc'', h'', fun z hz ↦ ?_⟩
  · simp only [List.length_append, undo, List.length_map, List.length_reverse, w, w',
      correctionWord_length]
    omega
  · obtain ⟨b, hz₁, hz₂, hn⟩ := hF z hz
    obtain ⟨hc, h⟩ := correctionWord_run (c := true) hr hs hu hp hz₁.1 hz₂.1 hn
    obtain ⟨hc', h'⟩ := correctionWord_run (c := true) hr hs hu' hp hz₁.2 hz₂.2 hn
    exact combine hc hc' h h'

/-- The alternating sweep has two blocks for each additional pair of turns. -/
theorem sweep_length (m n j : ℕ) : (sweep m n j).length = 2 * j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [sweep, List.length_cons, ih]; omega

/-- A floor-correction step in the fixed order-eight patch, given certified placements.
The two sweeps and their inverses contribute 124 blocks, and the conditional tests add four. -/
theorem isolate_eight {a' : ℂ} {u' : Word} {F : Set ℂ} (hd : ‖d‖ ≤ 1)
    (hu : TranslationSpelling 8 8 (255 / 2) u a)
    (hu' : TranslationSpelling 8 8 (255 / 2) u' a') (hp : TranslationSpelling 8 8 25 p d)
    (hx : x ∈ branch 8 8 128 (255 / 2) (sweep 8 8 15) a true)
    (hx' : x + gain 8 true * d ∈ branch 8 8 128 (255 / 2) (sweep 8 8 15) a true ∩
      branch 8 8 128 (255 / 2) (sweep 8 8 15) a' false)
    (hy : x + gain 8 true * d - d ∈ branch 8 8 128 (255 / 2) (sweep 8 8 15) a' false)
    (hF : ∀ z ∈ F, ∃ b, z ∈ branch 8 8 128 (255 / 2) (sweep 8 8 15) a b ∩
      branch 8 8 128 (255 / 2) (sweep 8 8 15) a' b ∧
      z + gain 8 b * d ∈ branch 8 8 128 (255 / 2) (sweep 8 8 15) a b ∩
        branch 8 8 128 (255 / 2) (sweep 8 8 15) a' b) :
    ∃ w : Word, w.length = 128 + 2 * (u.length + u'.length) + 4 * p.length ∧
      StrictClear 8 8 128 w x ∧
      (∀ v, (eval 8 8 128 w).2 (frame x v) = frame (x + gain 8 true * d - d) v) ∧
      ∀ z ∈ F, StrictClear 8 8 128 w z ∧ ∀ v, (eval 8 8 128 w).2 (frame z v) = frame z v := by
  have hs : slope 8 8 (sweep 8 8 15) = -1 :=
    sweep_slope (by decide) (by decide) ⟨4, rfl⟩ ⟨4, rfl⟩ 15
  obtain ⟨w, hw, h⟩ := isolateWord_run (by norm_num) (by norm_num) hs hu hu' hp hx hx' hy
    (F := F) (fun z hz ↦ by
      obtain ⟨b, hb, hb'⟩ := hF z hz
      have hgain : ‖gain 8 b‖ = 1 := by cases b <;> simp [gain, norm_inv]
      refine ⟨b, hb, hb', ?_⟩
      have h := norm_sub_le (z + gain 8 b * d) d
      have h' := norm_add_le z (gain 8 b * d)
      rw [norm_mul, hgain, one_mul] at h'
      linarith [hb.1.1])
  exact ⟨w, by rw [sweep_length] at hw; omega, h⟩

/-- Two inputs closer than twice their common rim margin retain their initial separation.
When both tests have the stated margin, opposite decisions would be at least `2 * e` apart. -/
theorem Clearance.dist_eq_of_lt (hr : 0 < r) (hx : Clearance m n r e w x)
    (hy : Clearance m n r e w y) (hxy : dist x y < 2 * e) :
    dist ((eval m n r w).1 x) ((eval m n r w).1 y) = dist x y := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨b, k⟩ := b
    let z := (eval m n r w).1 x
    let z' := (eval m n r w).1 y
    have hdist : dist z z' = dist x y := ih hx.1 hy.1
    have h₁ : e ≤ |dist z (center b) - r| := hx.2
    have h₂ : e ≤ |dist z' (center b) - r| := hy.2
    change dist ((gate m n r b ^ k).1 z) ((gate m n r b ^ k).1 z') = _
    by_cases h : dist z (center b) ≤ r <;> by_cases h' : dist z' (center b) ≤ r
    · have hz : (gate m n r b ^ k).1 z = rot m n b k z :=
        plane_of_frame (w := [(b, k)]) (by simpa only [eval_single] using power hr h k 0)
      have hz' : (gate m n r b ^ k).1 z' = rot m n b k z' :=
        plane_of_frame (w := [(b, k)]) (by simpa only [eval_single] using power hr h' k 0)
      rw [hz, hz', ← hdist]
      exact point_dist (m := m) (n := n) [(b, k)] z z'
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁
      rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h'))] at h₂
      linarith [dist_triangle z' z (center b), dist_comm z' z]
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))] at h₁
      rw [abs_of_nonpos (sub_nonpos.mpr h')] at h₂
      linarith [dist_triangle z z' (center b)]
    · have hz : (gate m n r b ^ k).1 z = z :=
        plane_of_frame (w := [(b, k)])
          (by simpa only [eval_single] using idle_frame hr.le (lt_of_not_ge h) k 0)
      have hz' : (gate m n r b ^ k).1 z' = z' :=
        plane_of_frame (w := [(b, k)])
          (by simpa only [eval_single] using idle_frame hr.le (lt_of_not_ge h') k 0)
      rw [hz, hz', hdist]

/-- At a jump in the floor adjustment, the common margin is at most half the distance
between the two sites whenever the displacement jump exceeds twice that distance. -/
theorem correction_margin_bound {d' : ℂ} (hr : 0 < r)
    (hx : Clearance m n r e w x) (hy : Clearance m n r e w y)
    (hx' : (eval m n r w).1 x = x + d) (hy' : (eval m n r w).1 y = y + d')
    (hjump : 2 * dist x y < dist d d') : 2 * e ≤ dist x y := by
  by_contra! h
  have he := hx.dist_eq_of_lt hr hy h
  rw [hx', hy'] at he
  have ht' := dist_triangle d ((x + d) - y) d'
  have h₁ : dist d ((x + d) - y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show d - (x + d - y) = -(x - y) by ring, norm_neg]
  have h₂ : dist ((x + d) - y) d' = dist (x + d) (y + d') := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ring
  rw [h₁, h₂, he] at ht'
  linarith

end TDCSG.Physics.SpinWrap
