/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.TangentOrbit
public import TDCSG.Physics.RadialScanRecords

/-!
# Physical lifts of the saturated tangent records

For the marked-return observer, only the upper source side is retained
on an equality edge. This gives the same choices as `RadialScan.SidePath`.
-/

@[expose] public section

namespace TDCSG.Smoothing.Tangent

noncomputable section

open Physics.RadialScan

/-- The observer keeps both sides of a strict edge and the upper side at equality. -/
abbrev SelectedSide {n : ℕ} (i j : Fin (n + 1)) (upper : Bool) : Prop :=
  i.val + j.val ≤ n ∧ (i.val + j.val = n → upper = true)

theorem card_selectedSide {n : ℕ} (i j : Fin (n + 1)) :
    Fintype.card {upper : Bool // SelectedSide i j upper} = edge ℕ n i j := by
  rcases lt_trichotomy (i.val + j.val) n with hl | he | hg
  · have ha (upper : Bool) : SelectedSide i j upper :=
      ⟨hl.le, fun h ↦ (hl.ne h).elim⟩
    simpa [edge, hl] using Fintype.card_congr (Equiv.subtypeUnivEquiv ha)
  · have hc : Fintype.card {upper : Bool // SelectedSide i j upper} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨true, he.le, fun _ ↦ rfl⟩,
        fun a ↦ Subtype.ext (a.property.2 he)⟩
    simpa [edge, he] using hc
  · have hz : IsEmpty {upper : Bool // SelectedSide i j upper} :=
      ⟨fun a ↦ (not_le_of_gt hg) a.property.1⟩
    rw [Fintype.card_eq_zero_iff.mpr hz]
    simp [edge, hg.not_gt, hg.ne']

/-- The edge labels in `SidePath` are zero for upper and one for lower. -/
def selectedSideEquiv {n : ℕ} (i j : Fin (n + 1)) :
    Fin (edge ℕ n i j) ≃ {upper : Bool // SelectedSide i j upper} where
  toFun k := ⟨decide (k.val = 0), by
    have hk := k.isLt
    simp only [SelectedSide, decide_eq_true_eq]
    rcases lt_trichotomy (i.val + j.val) n with hl | he | hg
    · exact ⟨hl.le, fun h ↦ (hl.ne h).elim⟩
    · simp [edge, he] at hk
      exact ⟨he.le, fun _ ↦ by omega⟩
    · simp [edge, hg.not_gt, hg.ne'] at hk⟩
  invFun s := ⟨if s.val then 0 else 1, by
    obtain ⟨u, h, he⟩ := s
    cases u <;> simp [edge] at he ⊢ <;> split_ifs <;> omega⟩
  left_inv k := by
    have hk := k.isLt
    apply Fin.ext
    simp only [decide_eq_true_eq]
    have hb : edge ℕ n i j ≤ 2 := by unfold edge; split_ifs <;> decide
    split <;> omega
  right_inv s := by
    apply Subtype.ext
    cases s with | mk u hu => cases u <;> rfl

theorem selectedSideEquiv_upper {n : ℕ} (i j : Fin (n + 1)) (k : Fin (edge ℕ n i j)) :
    (selectedSideEquiv i j k).val = true ↔ k.val = 0 :=
  decide_eq_true_iff

/-- The radial observer uses bins starting at zero, translated to windings by adding one. -/
def scanPath {n : ℕ} (p : ℤ → Fin (n + 1) × Bool) : Path :=
  fun i ↦ ((p i).1.val + 1, (p i).2)

theorem scanPath_injective (n : ℕ) :
    Function.Injective (scanPath (n := n)) := by
  intro p q he
  funext i
  obtain ⟨hb, hs⟩ := Prod.mk.inj (congrFun he i)
  refine Prod.ext (Fin.ext ?_) hs
  omega

theorem legal_scanPath {n : ℕ} {p : ℤ → Fin (n + 1) × Bool}
    (hp : ∀ i, SelectedSide (p i).1 (p (i + 1)).1 (p i).2) :
    Legal (n + 3) (scanPath p) := by
  intro i
  have he := (hp (i - 1)).1
  rw [sub_add_cancel] at he
  have hu := (p i).1.isLt
  unfold scanPath
  push_cast
  omega

/-- A selected marked return lifts to one fixed seed, with its full side and winding trace. -/
theorem selected_periodic_seed {n q m : ℕ} {h : ℝ} {p : ℤ → Fin (n + 1) × Bool}
    (hq : q ≠ 0) (hh : 0 < h) (hw : 4096 * (n + 3 : ℝ) ^ 3 * h ≤ 1)
    (hp : ∀ i, SelectedSide (p i).1 (p (i + 1)).1 (p i).2)
    (hk : Function.Periodic p (2 * (m : ℤ))) :
    ∃! a, (word q (n + 3) h)^[m] a = a ∧
      ∃ z, Orbit (n + 3) h z ∧ Reads (n + 3) h (scanPath p) z ∧ z 0 = a := by
  have hw' : 4096 * ((n + 3 : ℕ) : ℝ) ^ 3 * h ≤ 1 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hw
  apply unique_periodic_seed hq (by omega) hh hw' (legal_scanPath hp)
  intro i
  simp only [scanPath, hk i]

private def pathBin {n : ℕ} :
    {l : ℕ} → {a b : Fin (n + 1)} → SidePath n l a b → ℕ → Fin (n + 1)
  | 0, a, _, _, _ => a
  | _ + 1, a, _, _, 0 => a
  | _ + 1, _, _, p, i + 1 => pathBin p.2.2 i

private def pathSide {n : ℕ} :
    {l : ℕ} → {a b : Fin (n + 1)} → SidePath n l a b → ℕ → Bool
  | 0, _, _, _, _ => true
  | _ + 1, a, _, p, 0 => selectedSideEquiv a p.1 p.2.1
  | _ + 1, _, _, p, i + 1 => pathSide p.2.2 i

private theorem pathBin_first {n l : ℕ} {a b : Fin (n + 1)} (p : SidePath n l a b) :
    pathBin p 0 = a := by cases l <;> rfl

private theorem pathBin_last {n l : ℕ} {a b : Fin (n + 1)} (p : SidePath n l a b) :
    pathBin p l = b := by
  induction l generalizing a with
  | zero => exact p.property
  | succ l ih => exact ih p.2.2

private theorem pathSide_selected {n l : ℕ} {a b : Fin (n + 1)} (p : SidePath n l a b)
    {i : ℕ} (hi : i < l) : SelectedSide (pathBin p i) (pathBin p (i + 1)) (pathSide p i) := by
  induction l generalizing a i with
  | zero => omega
  | succ l ih =>
    cases i with
    | zero =>
      change SelectedSide a (pathBin p.2.2 0) ((selectedSideEquiv a p.1 p.2.1).val)
      rw [pathBin_first]
      exact (selectedSideEquiv a p.1 p.2.1).property
    | succ i => exact ih p.2.2 (by omega)

/-- Read a closed decorated path as a periodic two-sided scan starting at its marked bin. -/
@[no_expose] def closedScan {n l : ℕ} {a : Fin (n + 1)} (p : SidePath n l a a) :
    ℤ → Fin (n + 1) × Bool :=
  fun i ↦ (pathBin p (i % (l : ℤ)).toNat, pathSide p (i % (l : ℤ)).toNat)

theorem closedScan_start {n l : ℕ} {a : Fin (n + 1)} (p : SidePath n l a a) :
    (closedScan p 0).1 = a := by
  simp [closedScan, pathBin_first]

/-- The first source side of a nonempty closed record uses the given edge label. -/
theorem closedScan_first_upper {n l : ℕ} {a : Fin (n + 1)} (p : SidePath n (l + 1) a a) :
    (closedScan p 0).2 = true ↔ p.2.1.val = 0 := by
  simpa only [closedScan, Int.zero_emod, Int.toNat_zero, pathSide] using
    selectedSideEquiv_upper a p.1 p.2.1

theorem closedScan_periodic {n l : ℕ} {a : Fin (n + 1)} (p : SidePath n l a a) :
    Function.Periodic (closedScan p) (l : ℤ) := by
  intro i
  simp [closedScan, Int.add_emod_right]

theorem closedScan_selected {n l : ℕ} {a : Fin (n + 1)} (p : SidePath n l a a) (hl : 0 < l)
    (i : ℤ) : SelectedSide (closedScan p i).1 (closedScan p (i + 1)).1 (closedScan p i).2 := by
  let k := (i % (l : ℤ)).toNat
  have hc : (k : ℤ) = i % (l : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hkl : k < l := by
    have hm := Int.emod_lt_of_pos i (show (0 : ℤ) < l by omega)
    omega
  have he : (i + 1) % (l : ℤ) = ((k : ℤ) + 1) % (l : ℤ) := by
    rw [hc, Int.add_emod i 1, Int.add_emod (i % (l : ℤ)) 1, Int.emod_emod]
  have hs := pathSide_selected p hkl
  change SelectedSide (pathBin p k) (pathBin p ((i + 1) % (l : ℤ)).toNat) (pathSide p k)
  rw [he]
  rcases lt_or_eq_of_le (show k + 1 ≤ l by omega) with hk | hk
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simpa using hs
  · rw [show (k : ℤ) + 1 = l by omega, Int.emod_self, Int.toNat_zero, pathBin_first]
    rwa [hk, pathBin_last] at hs

private theorem path_ext {n l : ℕ} {a b : Fin (n + 1)} {p q : SidePath n l a b}
    (hb : ∀ i ≤ l, pathBin p i = pathBin q i) (hs : ∀ i < l, pathSide p i = pathSide q i) :
    p = q := by
  induction l generalizing a with
  | zero => exact Subtype.ext (Subsingleton.elim p.val q.val)
  | succ l ih =>
    obtain ⟨k, e, p⟩ := p
    obtain ⟨j, f, q⟩ := q
    have hk := hb 1 (by omega)
    change pathBin p 0 = pathBin q 0 at hk
    rw [pathBin_first, pathBin_first] at hk
    subst j
    have he := hs 0 (by omega)
    change (selectedSideEquiv a k e).val = (selectedSideEquiv a k f).val at he
    have hef := (selectedSideEquiv a k).injective (Subtype.ext he)
    have hpq : p = q :=
      ih (fun i hi ↦ hb (i + 1) (by omega)) (fun i hi ↦ hs (i + 1) (by omega))
    subst f
    subst q
    rfl

theorem closedScan_injective {n l : ℕ} {a : Fin (n + 1)} :
    Function.Injective (closedScan : SidePath n l a a → ℤ → Fin (n + 1) × Bool) := by
  intro p q he
  have hparts (i : ℕ) (hi : i < l) :
      (pathBin p i, pathSide p i) = (pathBin q i, pathSide q i) := by
    have hi' := congrFun he (i : ℤ)
    unfold closedScan at hi'
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast] at hi'
  apply path_ext
  · intro i hi
    rcases lt_or_eq_of_le hi with hl | rfl
    · exact congrArg Prod.fst (hparts i hl)
    · rw [pathBin_last, pathBin_last]
  · intro i hi
    exact congrArg Prod.snd (hparts i hi)

/-- Distinct decorated paths at the same anchor yield distinct physical seeds. -/
theorem sidePath_eq_of_seed_eq {n l : ℕ} {h : ℝ} {a : Fin (n + 1)} {z w : ℤ → ℂ}
    {p q : SidePath n l a a} (hz : Orbit (n + 3) h z) (hw : Orbit (n + 3) h w)
    (hp : Reads (n + 3) h (scanPath (closedScan p)) z)
    (hq : Reads (n + 3) h (scanPath (closedScan q)) w) (he : z 0 = w 0) : p = q := by
  rw [hz.eq_of_zero hw he] at hp
  exact closedScan_injective (scanPath_injective n (hp.eq hq))

/-- Each finite closed decorated path of even length lifts to a marked physical return. -/
theorem sidePath_periodic_seed {n q m : ℕ} {h : ℝ} {i : Fin (n + 1)}
    (p : SidePath n (2 * m) i i) (hq : q ≠ 0) (hm : 0 < m) (hh : 0 < h)
    (hw : 4096 * (n + 3 : ℝ) ^ 3 * h ≤ 1) :
    ∃! a, (word q (n + 3) h)^[m] a = a ∧
      ∃ z, Orbit (n + 3) h z ∧ Reads (n + 3) h (scanPath (closedScan p)) z ∧ z 0 = a := by
  apply selected_periodic_seed hq hh hw (closedScan_selected p (by omega))
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using closedScan_periodic p

end

end TDCSG.Smoothing.Tangent
