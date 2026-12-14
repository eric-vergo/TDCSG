/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TriangleMemorySpan

/-!
# A finite Knill–Laflamme test for all positive triangle words

Rows are indexed by the second word's input. Equality of the two output
positions then determines the first word's input. The sum over these rows
is the full complex overlap on the register.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TriangleMemory

open scoped ComplexConjugate

variable {k : ℕ}

abbrev Columns (k D : ℕ) := Fin D → Config k → ℂ

variable {D : ℕ} [NeZero D]

/-- Compression of a shift weighted on its input side. -/
def gram (J : Columns k D) (s : Site) (f : Config k → ℂ) (i j : Fin D) : ℂ :=
  ∑ x, f x * (conj (J i (rot s x)) * J j x)

/-- Weights with scalar compression for this shift. -/
def scalar (J : Columns k D) (s : Site) : Submodule ℂ (Config k → ℂ) where
  carrier := {f | ∀ i j, gram J s f i j = if i = j then gram J s f 0 0 else 0}
  zero_mem' := by simp [gram]
  add_mem' := by
    intro f g hf hg i j
    have he (i j : Fin D) : gram J s (f + g) i j = gram J s f i j + gram J s g i j := by
      simp [gram, add_mul, Finset.sum_add_distrib]
    rw [he, he, hf i j, hg i j]
    split <;> simp
  smul_mem' := by
    intro a f hf i j
    have he (i j : Fin D) : gram J s (a • f) i j = a * gram J s f i j := by
      simp [gram, mul_assoc, Finset.mul_sum]
    rw [he, he, hf i j]
    split <;> simp

/-- The coefficient in the product of the first adjoint with the second word. -/
def pair (s : Site) (f g : Config k → ℂ) (x : Config k) :=
  conj (f (rot s x)) * g x

/-- The Knill–Laflamme equations on a specified family of words. -/
def KL (J : Columns k D) (P : Word → Prop) : Prop :=
  ∀ a b, P a → P b →
    pair (shift b - shift a) (coeff a) (coeff b) ∈ scalar J (shift b - shift a)

/-- Read the position at the output in the original tensor basis. -/
def output (w : Word) (v : Config k → ℂ) (y : Config k) :=
  coeff w (rot (-shift w) y) * v (rot (-shift w) y)

omit [NeZero D] in
theorem overlap (J : Columns k D) (a b : Word) (i j : Fin D) :
    (∑ y, conj (output a (J i) y) * output b (J j) y) =
      gram J (shift b - shift a) (pair (shift b - shift a) (coeff a) (coeff b)) i j := by
  symm
  let e : Config k ≃ Config k :=
    ⟨rot (shift b), rot (-shift b), by intro; simp [rot_rot], by intro; simp [rot_rot]⟩
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  simp [e, output, pair, rot_rot, sub_eq_add_neg]
  ring

/-- The finite block test, with one equation for every occupation and shift. -/
def Blocks (J : Columns k D) : Prop :=
  ∀ (x : Config k) s, mask (occ x) ∈ scalar J s

variable {J : Columns k D} {L : ℕ}

theorem Blocks.all (h : Blocks J) : KL J (fun _ ↦ True) := by
  intro a b _ _
  apply of_masks (fun x ↦ h x _)
  intro x y he
  unfold pair
  rw [coeff_eq b he, coeff_eq a (y := rot (shift b - shift a) y) (by simp [occ_rot, he])]

private theorem extend_pair {s t : Site} {f g : Config k → ℂ}
    (h : KL J (fun w ↦ w.length ≤ L)) (hf : f ∈ samples k s L) (hg : g ∈ samples k t L) :
    pair (t - s) f g ∈ scalar J (t - s) := by
  unfold samples at hf hg
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, rfl, ha, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, rfl, hb, rfl⟩ := hg
      exact h a b ha hb
    | zero =>
      convert (scalar J (t - shift a)).zero_mem using 1
      funext x; simp [pair]
    | add f g _ _ hf hg =>
      convert (scalar J (t - shift a)).add_mem hf hg using 1
      funext x; simp [pair, mul_add]
    | smul c f _ hf =>
      convert (scalar J (t - shift a)).smul_mem c hf using 1
      funext x; simp [pair, mul_left_comm]
  | zero =>
    convert (scalar J (t - s)).zero_mem using 1
    funext x; simp [pair]
  | add f g _ _ hf hg =>
    convert (scalar J (t - s)).add_mem hf hg using 1
    funext x; simp [pair, add_mul]
  | smul c f _ hf =>
    convert (scalar J (t - s)).smul_mem (conj c) hf using 1
    funext x; simp [pair, mul_assoc]

private theorem split_test (x : Config k) {s t : Site} (h : KL J (fun w ↦ w.length ≤ L))
    (hs : cost s ≤ L) (ht : cost t ≤ L) (hl : k + cost s + cost t ≤ 2 * L) :
    mask (occ x) ∈ scalar J (t - s) := by
  let l := factors (occ x)
  let a := l.take (L - cost s)
  let b := l.drop (L - cost s)
  have he : a ++ b = l := List.take_append_drop _ _
  have hn : l.length = k := length_factors x
  have ha : cost s + a.length ≤ L := by simp only [a, List.length_take]; omega
  have hb : cost t + b.length ≤ L := by simp only [b, List.length_drop]; omega
  have hp := extend_pair h (test_mem (k := k) a (-(t - s)) ha) (test_mem b 0 hb)
  have hab (y : Config k) :
      test a y * test b y ≠ 0 ↔ occ y = occ x := by
    rw [← test_ne_iff x y]
    change _ ↔ test l y ≠ 0
    conv_rhs => rw [← he]
    simp [test]
  have hnz : conj (test a x) * test b x ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ((hab x).mpr rfl)
    exact mul_ne_zero (by simpa using h₁) h₂
  apply ((scalar J (t - s)).smul_mem_iff hnz).mp
  convert hp using 1
  funext y
  by_cases hy : occ y = occ x
  · simp [mask, pair, rot_rot, hy, test_eq a hy, test_eq b hy]
  · have hzero := not_ne_iff.mp (mt (hab y).mp hy)
    rcases mul_eq_zero.mp hzero with hz | hz <;> simp [mask, pair, rot_rot, hy, hz]

/-- The maximum length of either word can be bounded by `⌈(k+5)/2⌉`. -/
theorem blocks_of_short (hL : k + 5 ≤ 2 * L) (h : KL J (fun w ↦ w.length ≤ L)) :
    Blocks J := by
  intro x r
  rcases (show ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 by decide) r with rfl | rfl | rfl
  · exact split_test (s := 2) (t := 2) x h (by change 2 ≤ L; omega) (by change 2 ≤ L; omega)
      (by change k + 2 + 2 ≤ 2 * L; omega)
  · exact split_test (s := 2) (t := 0) x h (by change 2 ≤ L; omega) (by change 3 ≤ L; omega)
      (by change k + 2 + 3 ≤ 2 * L; omega)
  · exact split_test (s := 0) (t := 2) x h (by change 3 ≤ L; omega) (by change 2 ≤ L; omega)
      (by change k + 3 + 2 ≤ 2 * L; omega)

theorem kl_iff : KL J (fun _ ↦ True) ↔ Blocks J :=
  ⟨fun h ↦ blocks_of_short (L := k + 5) (by omega) (fun a b _ _ ↦ h a b trivial trivial),
    Blocks.all⟩

theorem short_iff (hL : k + 5 ≤ 2 * L) :
    KL J (fun w ↦ w.length ≤ L) ↔ KL J (fun _ ↦ True) :=
  ⟨fun h ↦ (blocks_of_short hL h).all, fun h a b _ _ ↦ h a b trivial trivial⟩

end TDCSG.Physics.TriangleMemory
