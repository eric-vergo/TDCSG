/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ChordReach
public import TDCSG.CriticalRadius.RestrictedOrbit
public import TDCSG.CriticalRadius.SwitchWalk

/-!
# Restricted orbits supported on finitely many lines

An infinite restricted orbit on finitely many lines gives a normalized switch walk on
finitely many lines. A finite repertoire of words with infinitely many reachable returns
to a chord gives such a restricted orbit.
-/

@[expose] public section

open Complex Metric Polynomial Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- Every point of `S` lies on one of finitely many real affine lines in `ℂ`. -/
def CoveredByLines (S : Set ℂ) : Prop :=
  ∃ T : Finset (ℂ × ℂ), ∀ x ∈ S, ∃ l ∈ T, ∃ t : ℝ, x = l.1 + (t : ℂ) * l.2

/-- An infinite restricted orbit on finitely many lines gives an infinite-range normalized
switch walk whose pulled-back centres are also covered by finitely many lines. -/
theorem exists_infinite_switch_walk_of_infinite_restrictedOrbit {n : ℕ} {r : ℝ} {K : Set ℂ}
    {p : ℂ} (hn : n ≠ 0) (hK : CoveredByLines K) (hp : (restrictedOrbit n r K p).Infinite) :
    ∃ a c : ℕ → ℂ, a 0 = c 0 ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, c (i + 1) ≠ c i) ∧ CoveredByLines (range a) := by
  classical
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, hswitch, heval⟩ :=
    SwitchWalk.exists_of_infinite_restrictedOrbit hn hp
  obtain ⟨T, hT⟩ := hK
  let centers : Finset ℂ := {leftCenter, rightCenter}
  let pullback (v : (ℂ × ℂ) × ℂ × ℂ) : ℂ × ℂ :=
    (p - (v.1.1 - v.2.1) / v.2.2, -v.1.2 / v.2.2)
  refine ⟨a, c, hzero, ha, hc, hactive, hstep, hswitch,
    (T.product (centers.product (nthRootsFinset n (1 : ℂ)))).image pullback, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨z, hz, hi⟩ := heval i
  obtain ⟨l, hl, t, ht⟩ := hT _ hi
  have hc' : c i ∈ centers := by simpa [centers] using hc i
  have hz' : z ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hz
  refine ⟨pullback (l, c i, z), Finset.mem_image_of_mem _ (Finset.mem_product.2
    ⟨hl, Finset.mem_product.2 ⟨hc', hz⟩⟩), t, ?_⟩
  calc
    a i = p - (l.1 + (t : ℂ) * l.2 - c i) / z := by
      rw [← ht, add_sub_cancel_left, mul_div_cancel_left₀ _ hz', sub_sub_cancel]
    _ = (pullback (l, c i, z)).1 + (t : ℂ) * (pullback (l, c i, z)).2 := by
      dsimp only [pullback]
      ring

private theorem CoveredByLines.union {S T : Set ℂ} (hS : CoveredByLines S)
    (hT : CoveredByLines T) : CoveredByLines (S ∪ T) := by
  classical
  obtain ⟨A, hA⟩ := hS
  obtain ⟨B, hB⟩ := hT
  refine ⟨A ∪ B, fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · obtain ⟨l, hl, t, ht⟩ := hA x hx
    exact ⟨l, Finset.mem_union_left _ hl, t, ht⟩
  · obtain ⟨l, hl, t, ht⟩ := hB x hx
    exact ⟨l, Finset.mem_union_right _ hl, t, ht⟩

private theorem CoveredByLines.rotation_image {S : Set ℂ} (hS : CoveredByLines S)
    (n : ℕ) (c : ℂ) : CoveredByLines (rotation n c '' S) := by
  classical
  obtain ⟨T, hT⟩ := hS
  let f (v : ℂ × ℂ) : ℂ × ℂ := (rotation n c v.1, Letter.factor n .a * v.2)
  refine ⟨T.image f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, hl, t, rfl⟩ := hT x hx
  refine ⟨f l, Finset.mem_image_of_mem _ hl, t, ?_⟩
  dsimp only [f, rotation, Letter.factor]
  ring

/-- The union of the images of `S` under at most `k` global forward rotations. -/
noncomputable def rotationImages (n : ℕ) (S : Set ℂ) : ℕ → Set ℂ
  | 0 => S
  | k + 1 =>
    let T := rotationImages n S k
    T ∪ (rotation n leftCenter '' T ∪ rotation n rightCenter '' T)

/-- Allowing more global rotations enlarges the union of the resulting images. -/
theorem rotationImages_mono (n : ℕ) (S : Set ℂ) :
    Monotone (rotationImages n S) :=
  monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl hx

private theorem coveredByLines_rotationImages {S : Set ℂ} (hS : CoveredByLines S)
    (n k : ℕ) : CoveredByLines (rotationImages n S k) := by
  induction k with
  | zero => exact hS
  | succ _ ih => exact ih.union ((ih.rotation_image n leftCenter).union
      (ih.rotation_image n rightCenter))

/-- Starting at depth `m`, `k` disk rotations stay inside the restriction whenever
it contains the global rotation images to depth `m + k`. -/
theorem restrictedReach_iterate_diskRotation {n : ℕ} {r : ℝ} {S : Set ℂ}
    {p x c : ℂ} {m k d : ℕ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hbound : m + k ≤ d) (hx : RestrictedReach n r (rotationImages n S d) p x)
    (hxS : x ∈ rotationImages n S m) :
    RestrictedReach n r (rotationImages n S d) p ((diskRotation n c r)^[k] x) ∧
      (diskRotation n c r)^[k] x ∈ rotationImages n S (m + k) := by
  induction k with
  | zero => exact ⟨hx, hxS⟩
  | succ k ih =>
    obtain ⟨hy, hyS⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    by_cases hball : (diskRotation n c r)^[k] x ∈ closedBall c r
    · rw [diskRotation_of_mem hball]
      have hzS : rotation n c ((diskRotation n c r)^[k] x) ∈ rotationImages n S (m + (k + 1)) := by
        apply Or.inr
        rcases mem_insert_iff.1 hc with rfl | hc
        · exact Or.inl (mem_image_of_mem _ hyS)
        · rw [mem_singleton_iff] at hc
          subst c
          exact Or.inr (mem_image_of_mem _ hyS)
      exact ⟨.step hy hc hball (rotationImages_mono n S hbound hzS), hzS⟩
    · rw [diskRotation_of_notMem hball]
      exact ⟨hy, rotationImages_mono n S (Nat.le_succ _) hyS⟩

private theorem inv_diskPerm_apply_eq_iterate {n : ℕ} (hn : n ≠ 0) (r : ℝ) (c x : ℂ) :
    (diskPerm n c r)⁻¹ x = (diskRotation n c r)^[n - 1] x := by
  rw [Equiv.Perm.inv_eq_iff_eq, diskPerm_apply,
    ← Function.iterate_succ_apply' (f := diskRotation n c r) (n - 1) x,
    show (n - 1).succ = n from Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
    iterate_diskRotation_self hn]
  rfl

private theorem letter_apply_eq_iterate {n : ℕ} (hn : n ≠ 0) (r : ℝ) (l : Letter) (x : ℂ) :
    ∃ k ≤ n, l.perm n r x = (diskRotation n l.center r)^[k] x := by
  cases l
  · exact ⟨1, Nat.one_le_iff_ne_zero.2 hn, rfl⟩
  · exact ⟨n - 1, Nat.sub_le .., inv_diskPerm_apply_eq_iterate hn r _ x⟩
  · exact ⟨1, Nat.one_le_iff_ne_zero.2 hn, rfl⟩
  · exact ⟨n - 1, Nat.sub_le .., inv_diskPerm_apply_eq_iterate hn r _ x⟩

/-- A word of length `w.length` needs at most `n * w.length` global rotations beyond
the depth of its starting point, since inverse turns can be taken forward. -/
theorem restrictedReach_applyWord {n : ℕ} {r : ℝ} {S : Set ℂ} {p x : ℂ} {m d : ℕ}
    {w : List Letter} (hn : n ≠ 0) (hbound : m + n * w.length ≤ d)
    (hx : RestrictedReach n r (rotationImages n S d) p x) (hxS : x ∈ rotationImages n S m) :
    RestrictedReach n r (rotationImages n S d) p (applyWord n r w x) := by
  induction w generalizing x m with
  | nil => exact hx
  | cons l w ih =>
    have hbound' : m + n + n * w.length ≤ d := by
      simp only [List.length_cons, Nat.mul_succ] at hbound
      omega
    have hc : l.center ∈ ({leftCenter, rightCenter} : Set ℂ) := by
      cases l
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    obtain ⟨k, hk, hl⟩ := letter_apply_eq_iterate hn r l x
    obtain ⟨hy, hyS⟩ := restrictedReach_iterate_diskRotation hc (show m + k ≤ d by omega) hx hxS
    rw [applyWord, hl]
    exact ih hbound' hy (rotationImages_mono n S (Nat.add_le_add_left hk _) hyS)

/-- An infinite set of chord returns with nonzero direction requires nonzero order. -/
theorem ne_zero_of_infinite_chordReach {n : ℕ} {r : ℝ} {p V : ℂ} {W : List (List Letter)}
    (hV : V ≠ 0) (h : {s | ChordReach n r p V W 0 s}.Infinite) : n ≠ 0 := by
  rintro rfl
  have hfix (w : List Letter) (z : ℂ) : applyWord 0 r w z = z := by
    induction w generalizing z with
    | nil => rfl
    | cons l w ih =>
      rw [applyWord, ih]
      cases l <;> simp [Letter.perm, permA, permB, diskPerm_zero]
  refine h ((finite_singleton (0 : ℝ)).subset ?_)
  intro s hs
  change ChordReach 0 r p V W 0 s at hs
  unfold ChordReach at hs
  induction hs with
  | refl => exact mem_singleton _
  | @tail t s _ hts ih =>
    obtain ⟨w, _, hw⟩ := hts
    rw [hfix] at hw
    have he := ofReal_injective (mul_right_cancel₀ hV (add_left_cancel hw))
    exact he ▸ ih

/-- Infinitely many reachable returns to a chord give an infinite restricted orbit
on the union of its images under a bounded number of rotations. -/
theorem infinite_restrictedOrbit_rotationImages_of_chordReach {n : ℕ} {r : ℝ} {p V : ℂ}
    {W : List (List Letter)} (hn : n ≠ 0) (hV : V ≠ 0)
    (h : {s | ChordReach n r p V W 0 s}.Infinite) :
    (restrictedOrbit n r
      (rotationImages n (range fun t : ℝ ↦ p + (t : ℂ) * V) (n * (W.map List.length).sum))
      p).Infinite := by
  let f (t : ℝ) : ℂ := p + (t : ℂ) * V
  let S := range f
  let d := n * (W.map List.length).sum
  have hf₀ : f 0 = p := by simp [f]
  refine infinite_of_injOn_mapsTo (f := f) ?_ ?_ h
  · intro t _ s _ hts
    exact Complex.ofReal_injective (mul_right_cancel₀ hV (add_left_cancel hts))
  · intro s hs
    change ChordReach n r p V W 0 s at hs
    unfold ChordReach at hs
    induction hs with
    | refl =>
      have hpS : p ∈ S := ⟨0, hf₀⟩
      change RestrictedReach n r (rotationImages n S d) p (f 0)
      rw [hf₀]
      exact .self (rotationImages_mono n S (Nat.zero_le d) hpS)
    | @tail t s _ hts ih =>
      obtain ⟨w, hw, he⟩ := hts
      change RestrictedReach n r (rotationImages n S d) p (f s)
      change applyWord n r w (f t) = f s at he
      rw [← he]
      have hwlen : w.length ≤ (W.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hw)
      have hbound : 0 + n * w.length ≤ d := by simpa [d] using Nat.mul_le_mul_left n hwlen
      exact restrictedReach_applyWord hn hbound ih (mem_range_self t)

/-- Infinitely many reachable returns to a chord give an infinite restricted orbit
supported on finitely many lines, including the intermediate points of the return words. -/
theorem exists_infinite_restrictedOrbit_of_chordReach {n : ℕ} {r : ℝ} {p V : ℂ}
    {W : List (List Letter)} (hn : n ≠ 0) (hV : V ≠ 0)
    (h : {s | ChordReach n r p V W 0 s}.Infinite) :
    ∃ K : Set ℂ, CoveredByLines K ∧ (restrictedOrbit n r K p).Infinite := by
  have hS : CoveredByLines (range fun t : ℝ ↦ p + (t : ℂ) * V) := by
    refine ⟨{(p, V)}, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨(p, V), Finset.mem_singleton_self _, t, rfl⟩
  exact ⟨_, coveredByLines_rotationImages hS n _,
    infinite_restrictedOrbit_rotationImages_of_chordReach hn hV h⟩

end TDCSG.CriticalRadius

end
