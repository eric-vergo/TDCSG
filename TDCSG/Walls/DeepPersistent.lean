/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepProgram
public import TDCSG.Walls.BranchSingle
import all TDCSG.Walls.Intrinsic

/-!
# Persistent jumps of compiled simple walks

All noninitial sites contribute discontinuities of the same completed word.
A full turn in an interior run would force an immediate return to the previous site.
-/

@[expose] public section

open Metric Filter Topology TDCSG.Family TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior.DeepTrace

variable {o a b c : Label} {w v : List Letter} {l : List Label} {x : ℂ} {r : ℝ}

private theorem first_pull (h : DeepTrace o w (a :: l) v) :
    pull 5 w (deepLetter a) = deepCenter o a := by
  cases h with
  | last he => exact he
  | step he _ _ _ => exact he

private theorem block_active {k : ℕ} (hk : 0 < k) {m : Letter}
    (hd : r < dist x (pull 5 w m)) :
    Active 5 r (List.replicate k m) (globalWord 5 w x) := by
  have he : walls 5 (List.replicate k m) = {m.center} := by
    simpa [pull, globalWord] using walls_block 5 [] m hk
  rw [active_iff, he]
  rw [dist_pull] at hd
  simpa using hd

/-- When all sites in a suffix are clear in the original frame, the suffix
is active from the unrestricted endpoint of the prefix. -/
theorem active_suffix (h : DeepTrace o w l v) (hb : l.getLast? = some b)
    (hc : ∀ a ∈ l, r < dist x (deepCenter o a)) :
    ∃ s, v ++ [deepLetter b] = w ++ s ∧ Active 5 r s (globalWord 5 w x) := by
  induction h with
  | @last w a ht =>
    obtain rfl := Option.some.inj hb
    have hd := hc a (by simp)
    rw [← ht, dist_pull] at hd
    exact ⟨[deepLetter a], rfl, hd, trivial⟩
  | @step w v a d l n ht hn _ _ ih =>
    rw [List.getLast?_cons_cons] at hb
    obtain ⟨s, hs, hact⟩ := ih hb (fun e he ↦ hc e (List.mem_cons_of_mem _ he))
    have hd := hc a (by simp)
    rw [← ht] at hd
    have hbase := block_active hn.1 hd
    refine ⟨List.replicate n (deepLetter a) ++ s, by rw [hs, List.append_assoc], ?_⟩
    rw [active_append, hbase.run_eq]
    rw [globalWord_append] at hact
    exact ⟨hbase, hact⟩

private theorem skip_full (w : List Letter) (a b : Label) :
    pull 5 (w ++ List.replicate 5 (deepLetter a)) (deepLetter b) =
      pull 5 w (deepLetter b) := by
  have hf : (inverseLetter (deepLetter a)).factor 5 = zeta 5 := by
    unfold deepLetter; split <;> rfl
  rw [pull_block, hf, zeta_pow (by decide : 0 < 5), one_mul, add_sub_cancel]
  rfl

private theorem same_disk {a b c : Label} (ha : changes (deepLetter a) (deepLetter b) = 1)
    (hc : changes (deepLetter b) (deepLetter c) = 1) : deepLetter a = deepLetter c := by
  unfold deepLetter at *
  split_ifs at * <;> first | rfl | contradiction

private theorem jump_of_previous (h : DeepTrace o w l v) (hb : l.getLast? = some b)
    (hw : Active 5 r w x) (hr : 0 < r) (hx : dist x (deepCenter o a) = r)
    (ha : a ∈ l) (hn : l.Nodup)
    (hd : ∀ p ∈ l, p ≠ a → r < dist x (deepCenter o p))
    (hi : Set.InjOn (deepCenter o) {p | p ∈ l})
    (hp : ∀ p, l.head? = some p → p = a → ∀ q, l.tail.head? = some q →
      changes (deepLetter p) (deepLetter q) = 1 →
      pull 5 w (deepLetter q) ≠ deepCenter o q) :
    ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) x := by
  induction h with
  | @last w c ht =>
    obtain rfl := Option.some.inj hb
    obtain rfl := List.mem_singleton.mp ha
    exact discontinuous_snoc (l := deepLetter a) (by decide) hr hw (by rw [ht]; exact hx)
  | @step w v c d l n ht hn' hch htail ih =>
    rw [List.getLast?_cons_cons] at hb
    by_cases hca : c = a
    · subst c
      have hlt : n < 5 := by
        have hle := hn'.2
        by_contra! hge
        have h5 := le_antisymm hle hge
        subst n
        apply hp a rfl rfl d (by simp) hch
        rw [← skip_full w a d]
        exact htail.first_pull
      obtain ⟨s, he, hs⟩ := htail.active_suffix hb (x := x) (r := r)
        (fun p hm ↦ hd p (List.mem_cons_of_mem _ hm) (fun he ↦ hn.notMem (he ▸ hm)))
      rw [he]
      exact Branch.discontinuous_block hn'.1 hlt hr hw (by rw [ht]; exact hx) hs
    · have hw' : Active 5 r (w ++ List.replicate n (deepLetter c)) x := by
        rw [active_append, hw.run_eq]
        exact ⟨hw, block_active hn'.1 (by rw [ht]; exact hd c (by simp) hca)⟩
      have ha' := (List.mem_cons.mp ha).resolve_left (Ne.symm hca)
      refine ih hb hw' ha' (List.nodup_cons.mp hn).2
        (fun p hm ↦ hd p (List.mem_cons_of_mem _ hm))
        (hi.mono (fun _ hm ↦ List.mem_cons_of_mem _ hm)) ?_
      intro p hp hpa q hq hchange he
      have hpd : d = p := Option.some.inj hp
      clear hpa
      subst p
      have hm : q ∈ d :: l := by
        cases l with
        | nil => simp at hq
        | cons e l => exact List.mem_cons_of_mem _ (Option.some.inj hq ▸ List.mem_cons_self ..)
      rw [← same_disk hch hchange, pull_block, sub_self, mul_zero, add_zero] at he
      have he' : deepCenter o c = deepCenter o q := ht.symm.trans he
      have heq := hi (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm) he'
      exact hn.notMem (heq.symm ▸ hm)

/-- A nontrivial first turn allows the initial site to contribute a jump as well. -/
theorem persistent_arc_of_start (h : DeepTrace o [] l v) (hb : l.getLast? = some b) {u : ℂ} {B : ℝ}
    (hc : l.IsChain (DeepNeighbor u B)) (hn : l.Nodup) (hu : GenericShift u)
    (hr : 0 < r) (hr' : r < 2 * (φ - 1)) (ha : a ∈ l)
    (hs : l.head? = some a → ∀ q, l.tail.head? = some q →
      pull 5 [] (deepLetter q) ≠ deepCenter o q) :
    ∃ U : Set ℂ, IsOpen U ∧ deepContact o a r ∈ U ∩ sphere (deepCenter o a) r ∧
      ∀ x ∈ U ∩ sphere (deepCenter o a) r, ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) x := by
  have hi : Set.InjOn (deepCenter o) {p | p ∈ l} := by
    intro p hp q hq he
    by_contra hne
    have hd := deepContact_clear (o := o) hu hc hq hp hne hr hr'
    rw [← he, dist_deepContact o p hr] at hd
    exact lt_irrefl _ hd
  let U := {x : ℂ | ∀ p ∈ l, p ≠ a → r < dist x (deepCenter o p)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (eventually_all_finite (List.finite_toSet l)).mpr fun p hp ↦ by
      by_cases hpa : p = a
      · simp [hpa]
      · filter_upwards [isOpen_lt continuous_const
          (continuous_id.dist (continuous_const (y := deepCenter o p))) |>.mem_nhds
          (hx p hp hpa)] with y hy _
        exact hy
  refine ⟨U, ho, ⟨fun p hp hne ↦ deepContact_clear hu hc hp ha
    hne.symm hr hr', dist_deepContact o a hr⟩, ?_⟩
  rintro y ⟨hy, he⟩
  refine h.jump_of_previous hb trivial hr he ha hn hy hi ?_
  rintro p hp rfl q hq _
  exact hs hp q hq

/-- An entire open arc at every noninitial site consists of jumps of the same word. -/
theorem persistent_arc (h : DeepTrace o [] l v) (hb : l.getLast? = some b) {u : ℂ} {B : ℝ}
    (hc : l.IsChain (DeepNeighbor u B)) (hn : l.Nodup) (hu : GenericShift u)
    (hr : 0 < r) (hr' : r < 2 * (φ - 1)) (ha : a ∈ l.tail) :
    ∃ U : Set ℂ, IsOpen U ∧ deepContact o a r ∈ U ∩ sphere (deepCenter o a) r ∧
      ∀ x ∈ U ∩ sphere (deepCenter o a) r, ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) x := by
  refine h.persistent_arc_of_start hb hc hn hu hr hr' (List.mem_of_mem_tail ha) ?_
  intro hp
  cases l with
  | nil => simp at hp
  | cons d l =>
    have he : d = a := Option.some.inj hp
    subst d
    exact (hn.notMem ha).elim

/-- The distinguished horizontal contact is a discontinuity of the completed word. -/
theorem persistent (h : DeepTrace o [] l v) (hb : l.getLast? = some b) {u : ℂ} {B : ℝ}
    (hc : l.IsChain (DeepNeighbor u B)) (hn : l.Nodup) (hu : GenericShift u)
    (hr : 0 < r) (hr' : r < 2 * (φ - 1)) (ha : a ∈ l.tail) :
    ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) (deepContact o a r) := by
  obtain ⟨_, -, hx, hh⟩ := h.persistent_arc hb hc hn hu hr hr' ha
  exact hh _ hx

/-- Every noninitial circle contributes infinitely many discontinuities. -/
theorem persistent_infinite (h : DeepTrace o [] l v) (hb : l.getLast? = some b)
    {u : ℂ} {B : ℝ} (hc : l.IsChain (DeepNeighbor u B)) (hn : l.Nodup) (hu : GenericShift u)
    (hr : 0 < r) (hr' : r < 2 * (φ - 1)) (ha : a ∈ l.tail) :
    {x | dist x (deepCenter o a) = r ∧
      ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) x}.Infinite := by
  obtain ⟨U, ho, hx, hh⟩ := h.persistent_arc hb hc hn hu hr hr' ha
  exact (infinite_arc (c := deepCenter o a) hr ho hx).mono
    fun y (hy : y ∈ U ∩ sphere (deepCenter o a) r) ↦ ⟨hy.2, hh y hy⟩

end TDCSG.Exterior.DeepTrace

end
