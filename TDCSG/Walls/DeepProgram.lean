/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepClearance
public import TDCSG.Walls.Intrinsic
public import TDCSG.Physics.ExteriorCuts
import all TDCSG.Walls.Intrinsic

/-!
# Compiling middle-level walks into exterior words

Every edge selects a forward run of one to five turns. The final test
remains pending, so its circle can be checked against the exact prefix walls.
-/

@[expose] public section

open TDCSG.Family TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior

/-- Level two uses the left disk, level three the right disk. -/
def deepLetter (a : Label) : Letter := if weight a = 2 then .a else .b

/-- The initial vertex is placed at the centre of its own test. -/
noncomputable def deepCenter (o a : Label) : ℂ :=
  (deepLetter o).center + 2 * (proj a - proj o)

/-- An ordered test trace from prefix w to prefix v. Each step records the
current pull, the positive run length, the change of disk and the remaining trace.
The last test is recorded before its letter is executed. -/
inductive DeepTrace (o : Label) : List Letter → List Label → List Letter → Prop
  | last {w : List Letter} {a : Label} (test : pull 5 w (deepLetter a) = deepCenter o a) :
      DeepTrace o w [a] w
  | step {w v : List Letter} {a b : Label} {l : List Label} {n : ℕ}
      (test : pull 5 w (deepLetter a) = deepCenter o a)
      (len : n ∈ Set.Icc 1 5) (change : changes (deepLetter a) (deepLetter b) = 1)
      (tail : DeepTrace o (w ++ List.replicate n (deepLetter a)) (b :: l) v) :
      DeepTrace o w (a :: b :: l) v

private theorem deep_step {u : ℂ} {B : ℝ} {a b : Label} (h : DeepNeighbor u B a b) :
    changes (deepLetter a) (deepLetter b) = 1 ∧ ∃ i : Fin 5,
      2 * (proj b - proj a) = dir i * ((deepLetter b).center - (deepLetter a).center) := by
  obtain ⟨⟨-, -, i, hi⟩, ha, hb⟩ := h
  unfold Deep at ha hb
  rcases hi with rfl | rfl
  · rw [map_add, weight_basis] at hb
    have he : weight a = 2 := by omega
    have ht : weight (a + basis i) ≠ 2 := by rw [map_add, he, weight_basis]; decide
    simp only [deepLetter, he, ite_true, ite_eq_right ht]
    refine ⟨by decide, i, ?_⟩
    rw [map_add, proj_basis, Letter.center, Letter.center, leftCenter, rightCenter]
    ring
  · rw [map_add, weight_basis] at ha
    have he : weight b = 2 := by omega
    have ht : weight (b + basis i) ≠ 2 := by rw [map_add, he, weight_basis]; decide
    simp only [deepLetter, he, ite_true, ite_eq_right ht]
    refine ⟨by decide, i, ?_⟩
    rw [map_add, proj_basis, Letter.center, Letter.center, leftCenter, rightCenter]
    ring

private theorem compile_from {u : ℂ} {B : ℝ} {o a : Label} {l : List Label}
    (h : (a :: l).IsChain (DeepNeighbor u B)) {w : List Letter}
    (hp : pull 5 w (deepLetter a) = deepCenter o a) :
    ∃ v, DeepTrace o w (a :: l) v := by
  induction l generalizing a w with
  | nil => exact ⟨_, .last hp⟩
  | cons b l ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hc, i, hi⟩ := deep_step hab
    have hf : deepLetter a = .a ∨ deepLetter a = .b := by unfold deepLetter; split <;> simp
    obtain ⟨n, hn, he⟩ := switch (by decide : 0 < 5) w _ (deepLetter b) hf i.val
    have hz : zeta 5 = Five.zeta := by simp [zeta, Letter.factor, Five.zeta]
    rw [hp, hz, ← dir, ← hi] at he
    have he' : pull 5 (w ++ List.replicate n (deepLetter a)) (deepLetter b) = deepCenter o b := by
      rw [he, deepCenter, deepCenter]
      ring
    obtain ⟨v, hv⟩ := ih ht he'
    exact ⟨v, .step hp hn hc hv⟩

/-- Compile a nonempty middle-level chain in its given order. -/
theorem compile_deepTrace {u : ℂ} {B : ℝ} {l : List Label} {o : Label}
    (h : l.IsChain (DeepNeighbor u B)) (ho : l.head? = some o) :
    ∃ v, DeepTrace o [] l v := by
  cases l with
  | nil => simp at ho
  | cons a l =>
    obtain rfl := Option.some.inj ho
    exact compile_from h (by simp [pull, globalWord, deepCenter])

namespace DeepTrace

variable {o a b : Label} {w v : List Letter} {l : List Label}

/-- The final pull is exactly the prescribed terminal centre. -/
theorem pull_last (h : DeepTrace o w l v) (hb : l.getLast? = some b) :
    pull 5 v (deepLetter b) = deepCenter o b := by
  induction h with
  | last ht => obtain rfl := Option.some.inj hb; exact ht
  | step _ _ _ _ ih => exact ih (List.getLast?_cons_cons ▸ hb)

/-- Earlier sites give every wall, including repeated sites. -/
theorem walls_eq (h : DeepTrace o w l v) :
    walls 5 v = walls 5 w ∪ deepCenter o '' {a | a ∈ l.dropLast} := by
  induction h with
  | last => simp
  | @step w v a b l n ht hn _ _ ih =>
    have he : {x | x ∈ (a :: b :: l).dropLast} =
        insert a {x | x ∈ (b :: l).dropLast} := by ext; simp
    rw [ih, walls_block 5 w _ hn.1, ht, he, Set.image_insert_eq]
    ext; simp; tauto

private theorem count (h : DeepTrace o w l v) (ha : l.head? = some a)
    (hb : l.getLast? = some b) :
    switches (v ++ [deepLetter b]) = switches (w ++ [deepLetter a]) + (l.length - 1) := by
  induction h generalizing a with
  | last =>
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    simp
  | @step w v c d l n _ hn hc _ ih =>
    obtain rfl := Option.some.inj ha
    rw [List.getLast?_cons_cons] at hb
    rw [ih (a := d) rfl hb]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt hn.1)
    rw [List.append_assoc, List.replicate_succ, List.cons_append, switches_append,
      afterLetter_replicate, afterLetter, afterLetter, hc]
    simp only [List.length_cons]
    omega

/-- Each edge costs exactly one switch in the word including the pending test. -/
theorem switches_eq (h : DeepTrace o [] l v) (hb : l.getLast? = some b) :
    switches (v ++ [deepLetter b]) = l.length - 1 := by
  obtain ⟨a, ha⟩ : ∃ a, l.head? = some a := by
    cases l with
    | nil => simp at hb
    | cons a _ => exact ⟨a, rfl⟩
  simpa [switches, afterLetter] using h.count ha hb

/-- The exact list of sites tested by the completed word. -/
theorem completed_walls (h : DeepTrace o [] l v) (hb : l.getLast? = some b) :
    walls 5 (v ++ [deepLetter b]) = deepCenter o '' {a | a ∈ l} := by
  rw [walls_snoc, h.pull_last hb, h.walls_eq, walls_nil, Set.empty_union]
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hb
  ext z
  simp only [List.dropLast_concat, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq,
    List.mem_append, List.mem_singleton]
  aesop

/-- A cover of the proposed last circle by the preceding disks precludes
all-active contact for the compiled prefix. -/
theorem blocked (h : DeepTrace o [] l v) (hb : l.getLast? = some b) {r : ℝ}
    (hcover : ∀ z : ℂ, ‖z - 2 * proj b‖ = r → ∃ a ∈ l.dropLast, ‖z - 2 * proj a‖ ≤ r)
    {x : ℂ} (hx : dist x (pull 5 v (deepLetter b)) = r) : ¬ Active 5 r v x := by
  let z := x - (deepLetter o).center + 2 * proj o
  have he (a : Label) : dist x (deepCenter o a) = ‖z - 2 * proj a‖ := by
    rw [dist_eq_norm, deepCenter]
    unfold z
    congr 1
    ring
  rw [h.pull_last hb, he] at hx
  obtain ⟨a, ha, hl⟩ := hcover z hx
  intro hact
  have hm : deepCenter o a ∈ walls 5 v := by
    rw [h.walls_eq]
    exact .inr ⟨a, ha, rfl⟩
  exact (active_iff.mp hact _ hm).not_ge ((he a).trans_le hl)

end DeepTrace

/-- A horizontal point of the test circle chosen by the level. -/
noncomputable def deepContact (o b : Label) (r : ℝ) : ℂ :=
  deepCenter o b + r * deepGap b

theorem dist_deepContact (o b : Label) {r : ℝ} (hr : 0 < r) :
    dist (deepContact o b r) (deepCenter o b) = r := by
  rw [dist_eq_norm, deepContact, add_sub_cancel_left, norm_mul, norm_deepGap, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem deepContact_clear {u : ℂ} (hu : GenericShift u) {B : ℝ} {a b o : Label} {l : List Label}
    (h : l.IsChain (DeepNeighbor u B)) (ha : a ∈ l) (hb : b ∈ l) (hne : b ≠ a)
    {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1)) :
    r < dist (deepContact o b r) (deepCenter o a) := by
  match l with
  | [] => simp at ha
  | [_] => simp at ha hb; exact (hne (hb.trans ha.symm)).elim
  | _ :: _ :: _ =>
    obtain ⟨⟨x, hx⟩, hda⟩ := deep_chain_sites h a ha
    obtain ⟨⟨y, hy⟩, hdb⟩ := deep_chain_sites h b hb
    rw [dist_comm, dist_eq_norm, show deepCenter o a - deepContact o b r =
      2 * (proj a - proj b) - r * deepGap b by unfold deepContact deepCenter; ring]
    exact deep_clearance hu hy hx hdb hda hne hr hr'

/-- For a simple walk below the clearance threshold the pending test gives
a genuine discontinuity of the completed word. -/
theorem DeepTrace.jump {o b : Label} {l : List Label} {v : List Letter}
    (h : DeepTrace o [] l v) (hb : l.getLast? = some b) {u : ℂ} {B : ℝ}
    (hc : l.IsChain (DeepNeighbor u B)) (hn : l.Nodup) (hu : GenericShift u)
    {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1)) :
    Active 5 r v (deepContact o b r) ∧ dist (deepContact o b r) (pull 5 v (deepLetter b)) = r ∧
      ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) (deepContact o b r) := by
  have he : dist (deepContact o b r) (pull 5 v (deepLetter b)) = r := by
    rw [h.pull_last hb, dist_deepContact o b hr]
  have ha : Active 5 r v (deepContact o b r) := by
    rw [active_iff, h.walls_eq, walls_nil, Set.empty_union]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hb
    change a ∈ (t ++ [b]).dropLast at ha
    rw [List.dropLast_concat] at ha
    exact deepContact_clear hu hc (by simp [ha]) (by simp)
      ((List.nodup_append.mp hn).2.2 a ha b (by simp)).symm hr hr'
  exact ⟨ha, he, discontinuous_snoc (by decide) hr ha he⟩

end TDCSG.Exterior

end
