/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumHinge

/-! # Two-sided search for short square–hexagon routes -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum.Hinge

open SpinMask LiftSpan

/-- A right input is active precisely on the hexagon blocks. -/
def rightOnly : Word → Site → Bool
  | [], _ => true
  | (b, _) :: w, i => (active b (run w i) == b) && rightOnly w i

/-- Sum of the hexagon exponents in multiplication order. -/
def total : Word → ℤ
  | [] => 0
  | (b, k) :: w => (if b then k else 0) + total w

/-- Input pairs on the five nonjoint hexagon sites. -/
def pair (j : Fin 10) : Site × Site :=
  ![(4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)] j

/-- The triple complementary to one pair. -/
def inside (j : Fin 10) (i : Site) : Bool :=
  4 ≤ i.val && i != (pair j).1 && i != (pair j).2

def testRoute (w : Word) : Bool :=
  w.length == 11 && total w % 6 == 0 &&
    decide (∃ j, ∀ i, inside j i → rightOnly w i)

def residues (b : Bool) : List ℤ := if b then [1, 2, 3, 4, 5] else [1, 2, 3]

def trials : ℕ → Bool → List Word
  | 0, _ => [[]]
  | n + 1, b => [] :: (residues b).flatMap fun j ↦ (trials n (!b)).map ((b, j) :: ·)

private abbrev Entry := ℕ × Word

private def key (p : Site → Site) : ℕ :=
  (p 0).val + 9 * ((p 1).val + 9 * ((p 2).val + 9 * ((p 3).val + 9 * ((p 4).val +
    9 * ((p 5).val + 9 * ((p 6).val + 9 * ((p 7).val + 9 * (p 8).val)))))))

private def first (u : Word) : Entry := (key (run (undo u) ∘ target), u)
private def last (v : Word) : Entry := (key (run v), v)

private def check : ℕ → List Entry → List Entry → Bool
  | 0, xs, ys => xs.all fun a ↦ ys.all fun b ↦ a.1 != b.1 || testRoute (a.2 ++ b.2)
  | n + 1, xs, ys =>
    let low := fun a : Entry ↦ a.1.testBit n
    check n (xs.filter low) (ys.filter low) &&
      check n (xs.filter (fun a ↦ !low a)) (ys.filter (fun a ↦ !low a))

private def pass (b : Bool) :=
  check 10 ((trials 5 b).map first) ((trials 6 (!b)).map last)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
-- Check both halves of all normalized trials beginning on the square.
private theorem pass_left : pass false = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
-- The hexagon allows five nonzero residues at the initial block.
private theorem pass_right : pass true = true := by
  decide +kernel

private theorem check_sound (n : ℕ) {xs ys : List Entry} (h : check n xs ys)
    {a b : Entry} (ha : a ∈ xs) (hb : b ∈ ys) (he : a.1 = b.1) :
    testRoute (a.2 ++ b.2) := by
  induction n generalizing xs ys with
  | zero =>
    rw [check, List.all_eq_true] at h
    simpa only [he, bne_self_eq_false, Bool.false_or] using List.all_eq_true.mp (h a ha) b hb
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    cases hn : a.1.testBit n
    · exact ih h.2 (List.mem_filter.mpr ⟨ha, by simp [hn]⟩)
        (List.mem_filter.mpr ⟨hb, by simp [← he, hn]⟩)
    exact ih h.1 (List.mem_filter.mpr ⟨ha, hn⟩)
      (List.mem_filter.mpr ⟨hb, by simp [← he, hn]⟩)

/-- Join a prefix undone from the target and a suffix run from the inputs.
Only equality of the two rows implies equality of keys is used. -/
theorem test_split {b : Bool} {u v : Word}
    (hu : u ∈ trials 5 b) (hv : v ∈ trials 6 (!b)) (h : run (u ++ v) = target) :
    testRoute (u ++ v) := by
  have he : run (undo u) ∘ target = run v := by
    funext i
    apply site_injective
    rw [Function.comp_apply, ← h, ← eval_position, ← eval_position, ← eval_position,
      eval_append, eval_undo, Prod.fst_inv, Prod.fst_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hp : pass b := by
    cases b
    · exact pass_left
    · exact pass_right
  exact check_sound 10 hp (List.mem_map.mpr ⟨u, hu, rfl⟩) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    (congrArg key he)

end TDCSG.Physics.RouteSpectrum.Hinge
end
