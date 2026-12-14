/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Cyclic polynomials of Bloom's two rulers

Gary S. Bloom, A counterexample to a theorem of S. Piccard, JCTA 22 (1977), 378–379.
Pack exponent counts in base 4096, larger than the total number of four-cycles.
Read the digits back in ascending order for the real sign and interval proofs.
-/

@[expose] public section

namespace TDCSG.Physics.HeatRecord.Bloom

/-- The two records use block indices along the same line. -/
def left : List ℕ := [0, 1, 4, 10, 12, 17]

/-- The second of Bloom's rulers. -/
def right : List ℕ := [0, 1, 8, 11, 13, 17]

def gap (a b : ℕ) := (a - b) ^ 2 + (b - a) ^ 2

/-- Squared distances on the strict upper triangle. -/
def pairs (s : List ℕ) := s.flatMap fun a ↦
  (s.filter (a < ·)).map fun b ↦ gap a b

theorem pair_agreement :
    (pairs left).Perm (pairs right) ∧ (pairs left).sum = 1364 := by
  decide +kernel

/-- Half the cyclic squared length on increasing triples. -/
def triples (s : List ℕ) := s.flatMap fun a ↦ (s.filter (a < ·)).flatMap fun b ↦
  (s.filter (b < ·)).map fun c ↦ (gap a b + gap b c + gap c a) / 2

/-- Half the cyclic squared length on ordered quadruples, allowing repeats. -/
def quads (s : List ℕ) := s.flatMap fun a ↦ s.flatMap fun b ↦ s.flatMap fun c ↦
  s.map fun d ↦ (gap a b + gap b c + gap c d + gap d a) / 2

def pack (s : List ℕ) : ℕ := (s.map (fun k ↦ 4096 ^ k)).sum

def difference : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | k + 1, a, b => ((↑(a % 4096) : ℤ) - ↑(b % 4096)) ::
      difference k (a / 4096) (b / 4096)

/-- The third trace difference after removing the six orderings of each triple. -/
def third := difference 230 (pack (triples left)) (pack (triples right))

/-- The full fourth trace difference before dividing by the fourth power of six. -/
def fourth := difference 579 (pack (quads left)) (pack (quads right))

/-- Horner evaluation of coefficients listed in ascending order. -/
noncomputable def value (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => c + x * value x cs

private def delta (a : ℤ) : List ℤ → List ℤ
  | [] => [-a]
  | c :: cs => (c - a) :: delta c cs

private theorem delta_eq (x : ℝ) (cs : List ℤ) (a : ℤ) :
    value x (delta a cs) = (1 - x) * value x cs - a := by
  induction cs generalizing a with
  | nil => simp [delta, value]
  | cons c cs ih =>
    rw [delta, value, ih, value]
    push_cast
    ring

private def cum (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (a + c) :: cum (a + c) cs

private def quotient := (cum 0 (cum 0 (cum 0 third))).take 227

set_option maxRecDepth 6000 in
private theorem factorization :
    delta 0 (delta 0 (delta 0 quotient)) = third := by decide +kernel

private theorem factor (x : ℝ) : value x third = (1 - x) ^ 3 * value x quotient := by
  rw [← factorization, delta_eq, delta_eq, delta_eq]
  push_cast
  ring

private def descending : List ℤ → Bool
  | [] => false
  | c :: cs => if 0 ≤ c then descending cs else cs.all (· < 0) && !cs.isEmpty

private theorem nonpos {x : ℝ} (hx : 0 < x) (cs : List ℤ) (hc : cs.all (· < 0)) :
    value x cs ≤ 0 := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [value]
    exact add_nonpos (by exact_mod_cast hc.1.le) (mul_nonpos_of_nonneg_of_nonpos hx.le (ih hc.2))

private theorem decrease {x y : ℝ} (hx : 0 < x) (hxy : x < y) (cs : List ℤ)
    (hc : cs.all (· < 0)) : value y cs ≤ value x cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have ht := hc.2
    rw [value, value]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (ih ht) (hx.trans hxy).le).trans
      (mul_le_mul_of_nonpos_right hxy.le (nonpos hx cs ht))) _

private theorem crosses {x y : ℝ} (hx : 0 < x) (hxy : x < y) (cs : List ℤ)
    (hc : descending cs) (hv : value x cs ≤ 0) : value y cs < value x cs := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [descending] at hc
    split at hc
    · rename_i h
      rw [value] at hv ⊢
      have h₀ : value x cs ≤ 0 := by
        by_contra! h'
        exact (add_pos_of_nonneg_of_pos (by exact_mod_cast h) (mul_pos hx h')).not_ge hv
      exact (add_lt_add_right
        ((mul_lt_mul_of_pos_left (ih hc h₀) (hx.trans hxy)).trans_le
          (mul_le_mul_of_nonpos_right hxy.le h₀)) _)
    · simp only [Bool.and_eq_true] at hc
      have hn : value x cs < 0 := by
        cases cs with
        | nil => simp at hc
        | cons d ds =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
          rw [value]
          exact add_neg_of_neg_of_nonpos (by exact_mod_cast hc.1.1)
            (mul_nonpos_of_nonneg_of_nonpos hx.le (nonpos hx ds hc.1.2))
      rw [value, value]
      exact add_lt_add_right ((mul_le_mul_of_nonneg_left (decrease hx hxy cs hc.1)
        (hx.trans hxy).le).trans_lt (mul_lt_mul_of_neg_right hxy hn)) _

set_option maxRecDepth 6000 in
private theorem signs : descending quotient := by decide +kernel

/-- A scaled lower endpoint rounded down at every multiplication. -/
private def lower (a b s : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs =>
    let t := lower a b s cs
    s * c * 1000000000000 + (if 0 ≤ t then a else b) * t / 1000000

private theorem lower_le {a b : ℤ} {x : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ x * (1000000 : ℝ)) (hb : x * (1000000 : ℝ) ≤ b) (s : ℤ) (cs : List ℤ) :
    (lower a b s cs : ℝ) ≤ s * value x cs * 1000000000000 := by
  induction cs with
  | nil => simp [lower, value]
  | cons c cs ih =>
    let t := lower a b s cs
    let u := if 0 ≤ t then a else b
    have he : ((u * t / 1000000 : ℤ) : ℝ) * 1000000 ≤ (u : ℝ) * t := by
      exact_mod_cast Int.ediv_mul_le (u * t) (by decide : (1000000 : ℤ) ≠ 0)
    have h : (u : ℝ) * t ≤ (x * 1000000) * t := by
      unfold u
      split
      · exact mul_le_mul_of_nonneg_right ha (by exact_mod_cast ‹0 ≤ t›)
      · exact mul_le_mul_of_nonpos_right hb (by exact_mod_cast (le_of_not_ge ‹¬0 ≤ t›))
    rw [lower, value]
    change ((s * c * 1000000000000 + u * t / 1000000 : ℤ) : ℝ) ≤ _
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
    change (t : ℝ) ≤ _ at ih
    linarith only [he.trans h, mul_le_mul_of_nonneg_left ih hx]

set_option maxRecDepth 6000 in

private theorem bounds :
    500000 < lower 956807 956807 1 third ∧
    2000000 < lower 956808 956808 (-1) third ∧
    -788000000000 < lower 956807 956808 1 fourth ∧
    786000000000 < lower 956807 956808 (-1) fourth := by decide +kernel

private theorem continuous_value (cs : List ℤ) : Continuous (fun x ↦ value x cs) := by
  induction cs with
  | nil => simp [value, continuous_const]
  | cons c cs ih =>
    simp only [value]
    exact continuous_const.add (continuous_id.mul ih)

/-- The sign changes strictly within a millionth of a unit. -/
theorem bracket :
    5 / 10000000 < value (956807 / 1000000) third ∧
    value (956808 / 1000000) third < -2 / 1000000 := by
  have h₁ := lower_le (a := 956807) (b := 956807) (x := 956807 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) 1 third
  have h₂ := lower_le (a := 956808) (b := 956808) (x := 956808 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (-1) third
  have h₃ : (500000 : ℝ) < lower 956807 956807 1 third := by exact_mod_cast bounds.1
  have h₄ : (2000000 : ℝ) < lower 956808 956808 (-1) third := by exact_mod_cast bounds.2.1
  push_cast at h₁ h₂
  constructor <;> linarith

/-- The fourth polynomial is strictly negative throughout the third polynomial's bracket. -/
theorem fourth_bounds {x : ℝ} (hx : x ∈ Set.Icc (956807 / 1000000) (956808 / 1000000)) :
    -788 / 1000 < value x fourth ∧ value x fourth < -786 / 1000 := by
  obtain ⟨hx, hy⟩ := hx
  have h := lower_le (a := 956807) (b := 956808) (x := x) (by linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  have h₁ := h 1 fourth
  have h₂ := h (-1) fourth
  have h₃ : (-788000000000 : ℝ) < lower 956807 956808 1 fourth := by
    exact_mod_cast bounds.2.2.1
  have h₄ : (786000000000 : ℝ) < lower 956807 956808 (-1) fourth := by
    exact_mod_cast bounds.2.2.2
  push_cast at h₁ h₂
  constructor <;> linarith

private theorem unique {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (h : value x third = 0) (g : value y third = 0) :
    x = y := by
  have hv (z : ℝ) (hz : z < 1) (he : value z third = 0) : value z quotient = 0 := by
    rw [factor] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_pos.mpr hz).ne')
  have hx' := hv x hx.2 h
  have hy' := hv y hy.2 g
  rcases lt_trichotomy x y with hl | rfl | hl
  · exact False.elim ((crosses hx.1 hl quotient signs hx'.le).ne (hy'.trans hx'.symm))
  · rfl
  · exact False.elim ((crosses hy.1 hl quotient signs hy'.le).ne (hx'.trans hy'.symm))

/-- There is exactly one exceptional argument for three copies, and four resolve it. -/
theorem separation : ∃ x ∈ Set.Ioo (0 : ℝ) 1, value x third = 0 ∧
    value x fourth < -786 / 1000 ∧
    ∀ y ∈ Set.Ioo (0 : ℝ) 1, value y third = 0 → y = x := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (a := 956807 / 1000000) (b := 956808 / 1000000)
    (by norm_num) (continuous_value third).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith [bracket.2], by linarith [bracket.1]⟩)
  have hi : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨x, hi, he, (fourth_bounds hx).2, fun _ hy h ↦ unique hy hi h he⟩

/-- Counts for the vacuum probability after canceling shared radii and extracting
the common factor. The remaining exponent step is twelve. -/
def vacuum := difference 281 (pack [33, 120, 280]) (pack [0, 208, 225])

private def vacuumQuotient := (cum 0 (cum 0 (cum 0 vacuum))).take 278

set_option maxRecDepth 6000 in
private theorem vacuum_certificate :
    delta 0 (delta 0 (delta 0 vacuumQuotient)) = vacuum ∧
      ∃ cs, vacuumQuotient = -1 :: cs ∧ cs.all (· < 0) := by
  refine ⟨?_, vacuumQuotient.tail, ?_⟩ <;> decide +kernel

theorem vacuum_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : value x vacuum < 0 := by
  have he : value x vacuum = (1 - x) ^ 3 * value x vacuumQuotient := by
    rw [← vacuum_certificate.1, delta_eq, delta_eq, delta_eq]
    push_cast
    ring
  rw [he]
  apply mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hx.2) _)
  obtain ⟨cs, hcs, hd⟩ := vacuum_certificate.2
  rw [hcs, value]
  exact add_neg_of_neg_of_nonpos (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos hx.1.le (nonpos hx.1 cs hd))

end TDCSG.Physics.HeatRecord.Bloom
