/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.Path

/-!
# Realizing paired direction lists in a strict half-plane
-/

@[expose] public section

open TDCSG.Family TDCSG.Five

namespace TDCSG.Exterior

/-- The displacement from a list of positive directions and a list of negative
directions, in physical coordinates. -/
noncomputable def pairedDisplacement (xs ys : List (Fin 5)) : ℂ :=
  2 * ((xs.map dir).sum - (ys.map dir).sum)

private theorem pairedDisplacement_cons (i j : Fin 5) (xs ys : List (Fin 5)) :
    pairedDisplacement (i :: xs) (j :: ys) =
      2 * (dir i - dir j) + pairedDisplacement xs ys := by
  simp only [pairedDisplacement, List.map_cons, List.sum_cons]
  ring

private theorem pairedDisplacement_cons_nil (i : Fin 5) :
    pairedDisplacement [i] [] = 2 * dir i := by simp [pairedDisplacement]

private theorem RunPairs.trans {allowed : ℕ → Prop} {u v w : List Letter} {m n : ℕ}
    (h₁ : RunPairs allowed u m v) (h₂ : RunPairs allowed v n w) :
    RunPairs allowed u (m + n) w := by
  induction h₂ with
  | zero => simpa using h₁
  | snoc _ hu hv bu bv ih =>
    exact .snoc ih hu hv bu bv

/-- Program prescribed successive positive and negative directions. If their
proper even and odd prefix centres satisfy a strict linear inequality, then
all newly tested centres satisfy it. -/
theorem exists_runPairs_of_directions (xs ys : List (Fin 5)) (hlen : xs.length = ys.length)
    (f : ℂ →+ ℝ) (B : ℝ) (w : List Letter)
    (hprev : ∀ c ∈ walls 5 w, f c < B)
    (heven : ∀ n < xs.length,
      f (pull 5 w .a + pairedDisplacement (xs.take n) (ys.take n)) < B)
    (hodd : ∀ n < xs.length,
      f (pull 5 w .a + pairedDisplacement (xs.take (n + 1)) (ys.take n)) < B) :
    ∃ v, RunPairs (· ≤ 5) w xs.length v ∧
      pull 5 v .a = pull 5 w .a + pairedDisplacement xs ys ∧
      ∀ c ∈ walls 5 v, f c < B := by
  induction xs generalizing ys w with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    exact ⟨w, .zero, by simp [pairedDisplacement], hprev⟩
  | cons i xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons j ys =>
      have hz : Exterior.zeta 5 = Five.zeta := by
        simp [Exterior.zeta, Letter.factor, Five.zeta]
      obtain ⟨u, v, hu, hv, hnext, hwall⟩ :=
        macrostep (n := 5) (by decide) w (i : ℕ) (j : ℕ)
      rw [hz, ← dir, ← dir] at hnext
      rw [hz, ← dir] at hwall
      let s := extend w u v
      have hs : pull 5 s .a = pull 5 w .a + 2 * (dir i - dir j) := hnext
      have ha : f (pull 5 w .a) < B := by
        simpa [pairedDisplacement] using heven 0 (by simp)
      have hb : f (pull 5 w .a + 2 * dir i) < B := by
        simpa [pairedDisplacement_cons_nil] using hodd 0 (by simp)
      have hw : ∀ c ∈ walls 5 s, f c < B := by
        intro c hc
        rw [show walls 5 s = _ from hwall] at hc
        rcases hc with hc | hc
        · rwa [hc]
        · rcases hc with hc | hc
          · rwa [hc]
          · exact hprev c hc
      have he (n : ℕ) (hn : n < xs.length) :
          f (pull 5 s .a + pairedDisplacement (xs.take n) (ys.take n)) < B := by
        simpa only [List.take_succ_cons, pairedDisplacement_cons, hs, add_assoc] using
          heven (n + 1) (by simpa using hn)
      have ho (n : ℕ) (hn : n < xs.length) :
          f (pull 5 s .a + pairedDisplacement (xs.take (n + 1)) (ys.take n)) < B := by
        have h := hodd (n + 1) (by simpa using hn)
        rw [List.take_succ_cons, List.take_succ_cons, pairedDisplacement_cons] at h
        simpa only [hs, add_assoc] using h
      obtain ⟨t, ht, htest, htested⟩ := ih ys (by simpa using hlen) s hw he ho
      have hfirst : RunPairs (· ≤ 5) w 1 s := .snoc .zero hu.1 hv.1 hu.2 hv.2
      refine ⟨t, by simpa [Nat.add_comm] using hfirst.trans ht, ?_, htested⟩
      rw [htest, hs, pairedDisplacement_cons, add_assoc]

end TDCSG.Exterior

end
