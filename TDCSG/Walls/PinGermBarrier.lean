/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PinGermBasic
import TDCSG.CriticalRadius.ChordReach

/-! # The forty oriented sites and their unique boundary contact -/

@[expose] public section

namespace TDCSG.Walls.PinGerm

open Five Five.Cyc CriticalRadius Metric Set
open TDCSG.Physics.HiddenLocation.Crop (origin)
open scoped goldenRatio

/-- The site where the critical left turn starts, for the unperturbed seed. -/
noncomputable def gate : ℂ := physical ⟨39, -17, 34, 6⟩

private abbrev State := Cyc × ℕ

private def start : State := (targetPoint pin - (targetPoint pin).mulZeta, 0)

private def contact : State := (⟨45, -50, 57, -22⟩, 1)

private def turn : Letter → ℕ
  | .a | .b => 4
  | .aInv | .bInv => 1

private def step (l : Letter) (s : State) : State :=
  (pentagon.step l s.1, (s.2 + turn l) % 5)

private noncomputable def point (h : ℂ) (s : State) : ℂ := embed s.1 + zeta ^ s.2 * h

private theorem point_start (h : ℂ) : point h start = y + h := by
  simp only [point, start, embed_sub, pow_zero, one_mul, y, physical]

private theorem point_contact (h : ℂ) : point h contact = gate + zeta * h := by
  have he : contact.1 = (⟨39, -17, 34, 6⟩ : Cyc) - (⟨39, -17, 34, 6⟩ : Cyc).mulZeta := by
    decide
  rw [point, he, embed_sub, show contact.2 = 1 by rfl, pow_one]
  rfl

theorem dist_gate (h : ℂ) : dist (gate + zeta * h) leftCenter = ‖v + h‖ := by
  have he : contact.1 - center .a = displacement.mulZeta := by decide
  have ht := congrArg embed he
  rw [embed_sub, embed_center, embed_mulZeta] at ht
  change embed contact.1 - leftCenter = zeta * v at ht
  rw [← point_contact, point, show contact.2 = 1 by rfl, pow_one, dist_eq_norm,
    add_sub_right_comm, ht, ← mul_add, norm_mul, norm_zeta, one_mul]

private theorem dist_point (h : ℂ) (s : State) : dist (point h s) (embed s.1) = ‖h‖ := by
  simp only [point, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, norm_zeta, one_pow,
    one_mul]

private theorem point_step (h : ℂ) (s : State) (l : Letter) :
    point h (step l s) = l.glob 5 (point h s) := by
  have he : zeta ^ turn l = l.factor 5 := by
    cases l <;> simp only [turn, Letter.factor, Nat.cast_ofNat, exp_rotationAngle_five,
      exp_two_pi_I_div_five, pow_one]
  simp only [point, step, pentagon_isSound.embed_step, zeta_pow_mod, pow_add, he, Letter.glob]
  ring

private def spell (w : String) : List Letter :=
  w.toList.map fun c ↦ match c with
    | 'l' => .a
    | 'r' => .b
    | 'L' => .aInv
    | _ => .bInv

private def run : List Letter → State → State
  | [], s => s
  | l :: w, s => run w (step l s)

private def cheap (s : State) (l : Letter) : Bool :=
  memCheckAt 610 0 origin ((10 : ℤ) • (s.1 - center l))

private def legal : List Letter → State → Bool
  | [], _ => true
  | l :: w, s => cheap s l && legal w (step l s)

private theorem cheap_le {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) {s : State} {l : Letter}
    (hc : cheap s l) : dist (point h s) l.center ≤ 62 / 25 := by
  have h₀ : embed origin = 0 := by simp [origin, embed]
  have hb := mem_closedBall_of_memCheckAt hc le_rfl
  rw [mem_closedBall, h₀, dist_zero_right, embed_smul, embed_sub, embed_center, norm_mul,
    ← dist_eq_norm] at hb
  norm_num at hb
  have hu : √(610 : ℝ) ≤ 247 / 10 := by rw [Real.sqrt_le_iff]; norm_num
  linarith [dist_triangle (point h s) (embed s.1) l.center, dist_point h s]

private theorem apply_run {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) {r : ℝ} (hr : 62 / 25 ≤ r)
    {s : State} {w : List Letter} (hw : legal w s) :
    applyWord 5 r w (point h s) = point h (run w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp hw
    have hm := mem_closedBall.mpr ((cheap_le hh hc).trans hr)
    rw [applyWord, Letter.perm_apply_of_mem hm, ← point_step, run, ih ht]

private def paths : List (List Letter) :=
  ["", "l", "L", "r", "R", "ll", "lr", "lR", "LL", "rr", "Rl", "RL", "RR", "lrl",
    "lrL", "lrr", "lRR", "Rll", "RLL", "RLr", "RLR", "lrll", "lrlr", "lrlR", "lrLL",
    "RLrr", "RLRl", "RLRL", "RLRR", "lrlrl", "lrlrL", "lrlrr", "lrlRR", "RLRll", "RLRLL",
    "RLRLr", "lrlrll", "lrlrlR", "lrlrLL", "RLRLrr"].map spell

private def states : List State := paths.map (fun w ↦ run w start)

private def lower (a b : ℤ) (x : Cyc) : Bool :=
  let u := x.mul x.conj
  nonnegCheck (b * u.c0 - a) (-b * u.c2)

private theorem lower_sound {a b : ℤ} {x : Cyc} (hc : lower a b x) :
    (a : ℝ) ≤ b * ‖embed x‖ ^ 2 := by
  have h₁ : (x.mul x.conj).c1 = 0 := by
    simp only [mul, conj, mulZeta, add_def, smul_def]
    ring
  have h₃ : (x.mul x.conj).c3 = (x.mul x.conj).c2 := by
    simp only [mul, conj, mulZeta, add_def, smul_def]
    ring
  have he := nonneg_of_nonnegCheck hc
  push_cast at he
  rw [norm_embed_sq h₁ h₃]
  linarith

private def check (s : State) (l : Letter) : Bool :=
  (cheap s l && decide (step l s ∈ states)) ||
    lower (25001 ^ 2) (10000 ^ 2) (s.1 - center l) ||
    decide (s = contact ∧ l = .a)

private theorem checks : states.all (fun s ↦ check s .a && check s .b && lower 1 100 s.1) := by
  decide +kernel

private theorem paths_legal : paths.all (fun w ↦ legal w start) := by decide +kernel

private theorem separated : states.Pairwise (fun a b ↦ lower 1 100 (a.1 - b.1) = true) := by
  decide +kernel

private theorem classify {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) {s : State} {l : Letter}
    (hc : check s l) :
    (dist (point h s) l.center < ‖v + h‖ ∧ step l s ∈ states) ∨
    ‖v + h‖ < dist (point h s) l.center ∨ (s = contact ∧ l = .a) := by
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (⟨hc, hs⟩ | hf) | hstar
  · exact Or.inl ⟨by linarith [cheap_le hh hc, (threshold_bounds hh).1], hs⟩
  · have hd := lower_sound hf
    rw [embed_sub, embed_center, ← dist_eq_norm] at hd
    push_cast at hd
    have hu : 25001 / 10000 ≤ dist (embed s.1) l.center :=
      (sq_le_sq₀ (by norm_num) dist_nonneg).mp (by linarith)
    exact Or.inr (Or.inl (by
      linarith [dist_triangle_left (embed s.1) l.center (point h s),
        dist_point h s, (threshold_bounds hh).2]))
  · exact Or.inr (Or.inr hstar)

private theorem checks_of_mem {s : State} (hs : s ∈ states) :
    (check s .a ∧ check s .b) ∧ lower 1 100 s.1 := by
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp checks s hs

private noncomputable def sites (h : ℂ) : List ℂ := states.map (point h)

private theorem perm_maps {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) {r : ℝ} (hr : r < ‖v + h‖)
    {l : Letter} (hl : l = .a ∨ l = .b) :
    MapsTo (l.perm 5 r) {x | x ∈ sites h} {x | x ∈ sites h} := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show x ∈ states.map (point h) from hx)
  by_cases hm : point h s ∈ closedBall l.center r
  · have hd := (mem_closedBall.mp hm).trans_lt hr
    have hc : check s l := by
      rcases hl with rfl | rfl
      · exact (checks_of_mem hs).1.1
      · exact (checks_of_mem hs).1.2
    rcases classify hh hc with ⟨_, ht⟩ | hf | ⟨rfl, rfl⟩
    · rw [Letter.perm_apply_of_mem hm, ← point_step]
      exact List.mem_map_of_mem ht
    · exact (hf.not_ge hd.le).elim
    · rw [point_contact, show Letter.a.center = leftCenter by rfl, dist_gate] at hd
      exact (lt_irrefl _ hd).elim
  · have he : l.perm 5 r (point h s) = point h s := by
      rcases hl with rfl | rfl <;> exact diskRotation_of_notMem hm
    rwa [he]

private theorem strictOrbit_eq {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    strictOrbit 5 ‖v + h‖ (y + h) = {x | x ∈ sites h} := by
  apply Subset.antisymm
  · rintro x ⟨r, hr, hx⟩
    have hs : y + h ∈ sites h := List.mem_map.mpr ⟨start, by decide +kernel, point_start h⟩
    have hn : 5 ≠ (0 : ℕ) := by decide
    exact orbit_subset (S := {x | x ∈ sites h}) hs
      (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (perm_maps hh hr (Or.inl rfl)))
      (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (perm_maps hh hr (Or.inr rfl))) hx
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show x ∈ states.map (point h) from hx)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    refine ⟨62 / 25, by linarith [(threshold_bounds hh).1], ?_⟩
    rw [← apply_run hh le_rfl (List.all_eq_true.mp paths_legal w hw), point_start]
    exact applyWord_mem_orbit w (mem_orbit_self _ _ _ _ _)

private theorem lower_dist {x : Cyc} (hc : lower 1 100 x) : 1 / 10 ≤ ‖embed x‖ := by
  have hd := lower_sound hc
  push_cast at hd
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by linarith)

private theorem sites_nodup {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) : (sites h).Nodup := by
  rw [sites, List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine separated.imp ?_
  intro a b hab he
  have hd := lower_dist hab
  rw [embed_sub, ← dist_eq_norm] at hd
  have ht := dist_triangle_left (embed a.1) (embed b.1) (point h a)
  rw [dist_point, he, dist_point] at ht
  linarith

/-- Every smaller radius confines the perturbed seed to the same finite set. -/
theorem strictOrbit_finite {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    (strictOrbit 5 ‖v + h‖ (y + h)).Finite := by
  rw [strictOrbit_eq hh]
  exact List.finite_toSet _

/-- All forty sites are attained strictly, and remain distinct across the closed ball. -/
theorem strictOrbit_ncard {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    (strictOrbit 5 ‖v + h‖ (y + h)).ncard = 40 := by
  classical
  rw [strictOrbit_eq hh, ← List.coe_toFinset, ncard_coe_finset,
    List.toFinset_card_of_nodup (sites_nodup hh), sites, List.length_map]
  decide +kernel

/-- The entire strict orbit stays quantitatively away from the origin. -/
theorem norm_ge_of_mem_strictOrbit {h z : ℂ} (hh : ‖h‖ ≤ 1 / 1000)
    (hz : z ∈ strictOrbit 5 ‖v + h‖ (y + h)) : 99 / 1000 ≤ ‖z‖ := by
  rw [strictOrbit_eq hh] at hz
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show z ∈ states.map (point h) from hz)
  have hd := dist_triangle_left (embed s.1) 0 (point h s)
  rw [dist_zero_right, dist_zero_right, dist_point] at hd
  linarith [lower_dist (checks_of_mem hs).2]

/-- A unique site and centre in the strict orbit meet at equality. -/
theorem strictOrbit_contact_iff {h z c : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    z ∈ strictOrbit 5 ‖v + h‖ (y + h) ∧ c ∈ ({leftCenter, rightCenter} : Set ℂ) ∧
      dist z c = ‖v + h‖ ↔ z = gate + zeta * h ∧ c = leftCenter := by
  rw [strictOrbit_eq hh]
  constructor
  · rintro ⟨hz, hc, he⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show z ∈ states.map (point h) from hz)
    obtain ⟨l, hl, rfl⟩ : ∃ l, check s l ∧ l.center = c := by
      rcases hc with rfl | rfl
      · exact ⟨.a, (checks_of_mem hs).1.1, rfl⟩
      · exact ⟨.b, (checks_of_mem hs).1.2, rfl⟩
    rcases classify hh hl with ⟨ht, _⟩ | ht | ⟨rfl, rfl⟩
    · exact (ht.ne he).elim
    · exact (ht.ne he.symm).elim
    · exact ⟨point_contact h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨List.mem_map.mpr ⟨contact, by decide +kernel, point_contact h⟩, by simp, dist_gate h⟩

/-- Six strict steps to the contact, the inverse left turn and a strict path out.
The left turn is the seventh letter in chronological order. -/
def escapeWord : List Letter :=
  [.a, .b, .a, .b, .a, .bInv, .aInv, .bInv, .aInv, .bInv, .aInv, .bInv, .a,
    .b, .a, .bInv, .aInv, .bInv, .a, .b, .a, .bInv, .aInv, .bInv, .a, .b,
    .a, .b, .aInv, .bInv, .aInv, .b, .a, .b, .aInv, .bInv, .aInv, .bInv, .bInv,
    .aInv, .bInv, .aInv, .b, .a, .b, .aInv, .bInv, .aInv, .b, .a, .b, .aInv,
    .bInv, .aInv, .bInv, .bInv, .aInv, .bInv, .aInv, .b, .a, .b, .aInv, .bInv, .aInv,
    .bInv, .bInv, .aInv, .bInv, .aInv, .b, .a, .b, .aInv, .bInv, .aInv, .b, .a,
    .b, .aInv, .bInv, .aInv, .bInv, .bInv, .aInv, .bInv, .aInv, .b, .a, .b, .aInv,
    .bInv, .aInv, .b, .a, .b, .aInv, .bInv, .aInv, .bInv, .a, .b, .a]

private def approach : List Letter := escapeWord.take 6

private def departure : List Letter := escapeWord.drop 7

theorem escapeWord_length : escapeWord.length = 103 := by decide +kernel

/-- The same chronological word reaches a rotation of the perturbation for every
seed in the closed ball, starting at its own critical radius. -/
theorem applyWord_escapeWord {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) {r : ℝ} (hr : ‖v + h‖ ≤ r) :
    applyWord 5 r escapeWord (y + h) = zeta ^ 4 * h := by
  have hl : 62 / 25 ≤ r := by linarith [(threshold_bounds hh).1]
  have ha : legal approach start := by decide +kernel
  have he : run approach start = contact := by decide +kernel
  have hm : point h contact ∈ closedBall Letter.aInv.center r := by
    rw [point_contact, mem_closedBall, show Letter.aInv.center = leftCenter by rfl, dist_gate]
    exact hr
  have hd : legal departure (step .aInv contact) := by decide +kernel
  have hz : run departure (step .aInv contact) = (origin, 4) := by decide +kernel
  rw [show escapeWord = approach ++ .aInv :: departure by decide +kernel,
    applyWord_append, ← point_start, apply_run hh hl ha, he, applyWord,
    Letter.perm_apply_of_mem hm, ← point_step, apply_run hh hl hd, hz]
  simp [point, origin, embed]

end TDCSG.Walls.PinGerm
