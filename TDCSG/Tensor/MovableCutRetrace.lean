/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MovableCutSparse
public import TDCSG.Tensor.MovableCutPlate

/-! # A seventeen-copy walk with eighteen distinct rows -/

@[expose] public section

open Set TDCSG.Five

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch.Retrace

/-- Start the outward traversal at position 25 and retrace in reverse order. -/
def position (x : Fin 17 × Bool) : Fin 34 :=
  if x.2 then ⟨24 - x.1.val, by omega⟩ else ⟨(25 + x.1.val) % 34, by omega⟩

noncomputable def order : Fin 17 × Bool ≃ Fin 34 := Equiv.ofBijective position (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨show ∀ i j, position i = position j → i = j by decide, by decide⟩)

def gap (j : Fin 18) : Fin 34 := ⟨(25 + j.val) % 34, by omega⟩

def fold (i : Fin 34) : Fin 18 :=
  ⟨if i.val < 9 then i.val + 9 else if i.val < 25 then 25 - i.val else i.val - 25, by
    split_ifs <;> omega⟩

/-- The 34 links in order. Negate the second site of each pair. -/
def pairs : Fin 34 → Fin 35 × Fin 35 :=
  ![(34, 0), (0, 1), (1, 2), (2, 26), (3, 3), (26, 4), (4, 5), (5, 6),
    (29, 29), (6, 31), (9, 10), (11, 28), (12, 8), (7, 12), (16, 9), (10, 16),
    (31, 27), (8, 30), (28, 32), (30, 7), (27, 17), (13, 13), (32, 11), (14, 14),
    (15, 15), (17, 18), (18, 19), (19, 20), (20, 21), (21, 33), (22, 22), (33, 23),
    (23, 24), (25, 25)]

def site (x : Fin 34 × Bool) : Cyc :=
  if x.2 then zero - representative (pairs x.1).2 else representative (pairs x.1).1

def vector (i : Fin 34) := site (i, false) - site (i, true)

/-- The eighteen lines in traversal order. -/
def cuts : Fin 18 → ℤ × ℤ × ℤ :=
  ![(-4, 16, -1), (-3, 10, -1), (-8, 23, -1), (-3, 7, -1), (-4, 8, -1),
    (-3, 5, -1), (-4, 5, -1), (-8, 9, -2), (-3, 2, 0), (4, 1, -2), (2, 1, -1),
    (6, 5, -1), (8, 9, -2), (4, 5, -1), (3, 5, -1), (4, 8, -1), (3, 7, -1),
    (8, 23, -1)]

private def test (j : Fin 18) (i : Fin 34) :=
  let (a, b, c) := cuts j
  lineTest a b c (site (i, decide (i < gap j))) &&
    lineTest a b (-c) (zero - site (i, !decide (i < gap j)))

noncomputable def table (v : Word 17) (i : Fin 34) : Word 17 := walk order v i.val

noncomputable def placement (v : Word 17) : Fin 17 × Site → ℂ :=
  (Cyc.embed ∘ site) ∘ linkLabel order v

private theorem passed : ∀ j i, test j i = true := by decide +kernel

private theorem right (i : Fin 34) : 0 < (vector i).embed.re := by
  apply right_of_check
  revert i
  decide +kernel

private theorem slopes :
    StrictMono fun i ↦ (vector i).embed.im / (vector i).embed.re := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply slope_lt (right _) (right _)
  revert i
  decide +kernel

private theorem site_mem (x : Fin 34 × Bool) :
    site x ∈ (symmetric representatives).toFinset := by
  have h (i : Fin 35) : representative i ∈ representatives := List.get_mem _ _
  rw [List.mem_toFinset]
  unfold site
  split <;> simp only [symmetric, List.mem_cons, List.mem_append, List.mem_map]
  · exact Or.inr (Or.inr ⟨_, h _, rfl⟩)
  · exact Or.inr (Or.inl (h _))

private theorem injective : Function.Injective (Cyc.embed ∘ site) := by
  let s := (symmetric representatives).toFinset
  have he : (Cyc.embed '' (s : Set Cyc)).encard = 71 := by
    rw [← at_switch, orbit_eq]
    rfl
  have hs : (s : Set Cyc).encard = 71 := by
    rw [encard_coe_eq_coe_finsetCard]
    have hn : s.card = 71 := by
      rw [show s = (symmetric representatives).toFinset from rfl,
        List.toFinset_card_of_nodup (by decide +kernel)]
      decide
    rw [hn]
    rfl
  have hi := s.finite_toSet.injOn_of_encard_image_eq (he.trans hs.symm)
  have hd : ∀ x y, site x = site y → x = y := by decide +kernel
  exact fun x y h ↦ hd _ _ (hi (site_mem x) (site_mem y) h)

private theorem folded (v : Word 17) (i : Fin 34) :
    table v i = table v (gap (fold i)) := by
  have hc : ∀ (l : Fin 34) (j : Fin 17) (b : Bool),
      (b ^^ decide (position (j, false) < l) ^^ decide (position (j, true) < l)) =
      (b ^^ decide (position (j, false) < gap (fold l)) ^^
        decide (position (j, true) < gap (fold l))) := by decide +kernel
  exact funext fun j ↦ hc i j (v j)

/-- Count actual words, without multiplicities. -/
theorem rows (v : Word 17) : (range (table v)).encard = 18 := by
  have he : range (table v) = range (table v ∘ gap) := by
    ext w
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨fold i, (folded v i).symm.trans hi⟩, fun ⟨j, hj⟩ ↦ ⟨gap j, hj⟩⟩
  have sep : ∀ i j : Fin 18, i ≠ j → ∃ k : Fin 17, ∀ b : Bool,
      (b ^^ decide (position (k, false) < gap i) ^^ decide (position (k, true) < gap i)) ≠
      (b ^^ decide (position (k, false) < gap j) ^^ decide (position (k, true) < gap j)) := by
    decide +kernel
  have hi : Function.Injective (table v ∘ gap) := by
    intro i j h
    by_contra hne
    obtain ⟨k, hk⟩ := sep i j hne
    exact hk (v k) (congrFun h k)
  rw [he, hi.encard_range, ENat.card_eq_coe_fintype_card]
  simp

private theorem below {a b c : ℤ} {x : Cyc} (hb : 0 < b)
    (ht : lineTest a b (-c) (zero - x) = true) :
    x.embed.im + 2 * a * zeta.im / b * x.embed.re < c * zeta.im / b := by
  have hn := lineTest_sound hb ht
  simp only [Cyc.embed_sub, embed_zero, zero_sub, Complex.neg_im, Complex.neg_re,
    Int.cast_neg, neg_mul, neg_div, mul_neg, ← neg_add, neg_lt_neg_iff] at hn
  exact hn

private theorem split (j : Fin 18) (i : Fin 34) :
    let a : ℝ := 2 * (cuts j).1 * zeta.im / (cuts j).2.1
    let t : ℝ := (cuts j).2.2 * zeta.im / (cuts j).2.1
    let x := (site (i, !decide (i < gap j))).embed
    let y := (site (i, decide (i < gap j))).embed
    x.im + a * x.re < t ∧ t < y.im + a * y.re := by
  have hb : ∀ k, 0 < (cuts k).2.1 := by decide
  obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp (passed j i)
  exact ⟨below (hb j) h₂, lineTest_sound (hb j) h₁⟩

private theorem strict (v : Word 17) (j : Fin 18) :
    ∃ θ t b, StrictCut (placement v) θ t (table v (gap j)) b := by
  have h := Sweep.strict_of_split order v (gap j) (p := Cyc.embed ∘ site)
    (u := 2 * (cuts j).1 * zeta.im / (cuts j).2.1)
    (t := (cuts j).2.2 * zeta.im / (cuts j).2.1) (split j)
  exact ⟨_, _, _, h⟩

/-- A walk fits at the full site width when its return leg repeats the outward rows.
The order of the links and the physical sites are independent of the initial word. -/
theorem seventeen (v : Word 17) :
    (∀ x, placement v x ∈ orbit 5 5 radius radius 0) ∧ MovableTable (placement v) (table v) := by
  constructor
  · intro x
    rw [orbit_eq]
    exact ⟨_, site_mem (linkLabel order v x), rfl⟩
  have he (x) : switchVector (placement v) v x = (vector (order x)).embed := by
    simp [switchVector, placement, linkLabel, vector, Cyc.embed_sub, -Bool.not_and]
  apply movable_of_order (z := placement v) (by decide) order v
    (injective.comp (linkLabel order v).injective)
  · intro x
    rw [he]
    exact right _
  · simpa only [he, order.apply_symm_apply] using slopes
  · intro k
    change ∃ θ t b, StrictCut (placement v) θ t (table v k) b
    rw [folded v k]
    exact strict v _

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch.Retrace
