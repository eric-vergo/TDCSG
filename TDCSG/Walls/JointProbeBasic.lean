/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SwapTranscript

/-!
# Preset discrimination by returning excursions
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Scan.JointProbe

variable {n D : ℕ} {r : ℝ} {S : Finset ℂ}

/-- Records of a list of separate experiments, each starting at the same site. -/
noncomputable def records (n : ℕ) (r : ℝ) (F : List (List Letter)) (x : ℂ) :=
  F.map fun w ↦ bits n r w x

private theorem refine_records {F : List (List Letter)} {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (he : records n r F x = records n r F y)
    {w : List Letter} (hw : bits n r w x ≠ bits n r w y) :
    (S.image (records n r F)).card < (S.image (records n r (w :: F))).card := by
  let T := S.image (records n r (w :: F))
  have ht : T.image List.tail = S.image (records n r F) := by
    rw [Finset.image_image]
    rfl
  rw [← ht]
  apply lt_of_le_of_ne Finset.card_image_le
  intro h
  have hxy := Finset.card_image_iff.mp h (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ hy) he
  exact hw (List.cons.inj hxy).1

private theorem refine_to_injective (h : ∀ x ∈ S, ∀ y ∈ S, Same n r D x y → x = y)
    (k : ℕ) (F : List (List Letter)) (hb : ∀ w ∈ F, w.length ≤ D)
    (hk : S.card ≤ (S.image (records n r F)).card + k) :
    ∃ G : List (List Letter), G.length ≤ F.length + k ∧
      (∀ w ∈ G, w.length ≤ D) ∧ Set.InjOn (records n r G) ↑S := by
  induction k generalizing F with
  | zero =>
    exact ⟨F, le_rfl, hb, Finset.card_image_iff.mp (le_antisymm Finset.card_image_le hk)⟩
  | succ k ih =>
    by_cases hi : Set.InjOn (records n r F) ↑S
    · exact ⟨F, Nat.le_add_right .., hb, hi⟩
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨x, hx, y, hy, he, hne⟩ := hi
    have hd : ¬Same n r D x y := fun ha ↦ hne (h x hx y hy ha)
    unfold Same at hd
    push Not at hd
    obtain ⟨w, hw, hdiff⟩ := hd
    have hlt := refine_records (S := S) hx hy he hdiff
    have hu : ∀ u ∈ w :: F, u.length ≤ D := List.forall_mem_cons.mpr ⟨hw, hb⟩
    obtain ⟨G, hl, ht⟩ := ih (w :: F) hu (by omega)
    exact ⟨G, by rw [List.length_cons] at hl; omega, ht⟩

/-- A separating family with arbitrary size can be compressed to at most one
fewer test than candidates, without increasing the maximum query depth. -/
theorem exists_menu (h : ∀ x ∈ S, ∀ y ∈ S, Same n r D x y → x = y) :
    ∃ F : List (List Letter), F.length ≤ S.card - 1 ∧
      (∀ w ∈ F, w.length ≤ D) ∧ Set.InjOn (records n r F) ↑S := by
  have hk : S.card ≤ (S.image (records n r [])).card + (S.card - 1) := by
    rcases S.eq_empty_or_nonempty with he | he
    · simp [he]
    have := (he.image (records n r [])).card_pos
    omega
  simpa only [List.length_nil, zero_add] using
    refine_to_injective h (S.card - 1) [] (by simp) hk

private theorem schedule_length {F : List (List Letter)} (hb : ∀ w ∈ F, w.length ≤ D) :
    (schedule F).length ≤ 2 * F.length * D := by
  induction F with
  | nil => simp [schedule]
  | cons w F ih =>
    obtain ⟨hw, ht⟩ := List.forall_mem_cons.mp hb
    have := ih ht
    rw [show schedule (w :: F) = (w ++ undo w) ++ schedule F from rfl,
      List.length_append, List.length_append, length_undo, List.length_cons,
      Nat.mul_succ, Nat.add_mul]
    omega

/-- One fixed word makes every separate observation and returns every input.
Duplicate candidates in a list need only be counted once in its finset. -/
theorem exists_schedule (h : ∀ x ∈ S, ∀ y ∈ S, Same n r D x y → x = y) :
    ∃ F : List (List Letter), F.length ≤ S.card - 1 ∧
      (∀ w ∈ F, w.length ≤ D) ∧ (schedule F).length ≤ 2 * (S.card - 1) * D ∧
      (∀ x, applyWord n r (schedule F) x = x) ∧ Set.InjOn (bits n r (schedule F)) ↑S := by
  obtain ⟨F, hl, hb, hi⟩ := exists_menu h
  refine ⟨F, hl, hb, (schedule_length hb).trans (by gcongr), apply_schedule n r F, ?_⟩
  intro x hx y hy he
  exact hi hx hy (List.map_congr_left fun _ hw ↦ bits_of_schedule he hw)

open Five

local notation "r₅" => (5 / 2 : ℝ)

/-- Explicit joint cost in the fivefold closed zero orbit at radius five halves. -/
theorem returning_five_halves {L : ℕ} (s : List ℂ) (hs : ∀ x ∈ s, x ∈ depthImage r₅ L) :
    ∃ w : List Letter, w.length ≤ 2 * (s.toFinset.card - 1) * (28 * L ^ 2 + 5 * L) ∧
      (∀ x, applyWord 5 r₅ w x = x) ∧ ∀ x ∈ s, ∀ y ∈ s,
        bits 5 r₅ w x = bits 5 r₅ w y → x = y := by
  have h (x) (hx : x ∈ s.toFinset) := hs x (List.mem_toFinset.mp hx)
  obtain ⟨F, -, -, hb, hr, hi⟩ := exists_schedule (S := s.toFinset)
    (fun x hx y hy ↦ (SwapTranscript.same_five_halves_iff (h x hx) (h y hy)).mp)
  exact ⟨schedule F, hb, hr, fun _ hx _ hy ↦
    hi (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)⟩

/-- The decoder can be chosen before any incidence table is specified. -/
theorem read_relation {w : List Letter} {A : Set ℂ} (h : Set.InjOn (bits n r w) A) :
    ∃ f : List Bool → ℂ, ∀ R : ℂ → ℂ → Prop, ∀ x ∈ A, ∀ y ∈ A,
      R (f (bits n r w x)) (f (bits n r w y)) ↔ R x y := by
  refine ⟨Function.invFunOn (bits n r w) A, fun R x hx y hy ↦ ?_⟩
  rw [h.leftInvOn_invFunOn hx, h.leftInvOn_invFunOn hy]

end TDCSG.Scan.JointProbe

end
