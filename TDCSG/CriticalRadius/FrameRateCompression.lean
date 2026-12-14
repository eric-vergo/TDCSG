/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameRateRank

/-!
# Compressing paths modulo a rational subspace

If equal labels force equal offsets modulo a subspace, a short representative
exists for every occupied label. An edge followed by reduction to a representative
costs at most four times the number of labels in conjugate size. The representatives
need not lift to legal paths.
-/

@[expose] public section

open Complex Set Submodule TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.CriticalRadius.FrameRate

variable {m n i j : ℕ} {u b c : ℂ} {A : Set ℂ} {P : Submodule ℚ ℂ}
  {f g : ℂ × ℂ} {α : Type*} {T : Finset α} {color : ℂ × ℂ → α}

private theorem increment (hN : m.lcm n ≠ 0) (h : Path m n A i (u, b))
    (ht : Turn m n j c) :
    CyclotomicSize (m.lcm n) 2 (offset (Letter.factor j .a * u,
      c + Letter.factor j .a * (b - c)) - offset (u, b)) := by
  let a := Letter.factor j .a
  have ha : a ^ (m.lcm n) = 1 := ht.pow hN
  have hu : u ^ (m.lcm n) = 1 := (h.bounds hN).1
  have hu' := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one hu hN).trans_ne one_ne_zero)
  have ha' := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one ha hN).trans_ne one_ne_zero)
  have hs := CyclotomicSize.of_pow_eq_one hN (show (a * u)⁻¹ ^ (m.lcm n) = 1 by
    rw [inv_pow, mul_pow, ha, hu, mul_one, inv_one])
  have hc := ht.center (m.lcm n)
  convert hs.mul (hc.sub ((CyclotomicSize.of_pow_eq_one hN ha).mul hc)) using 1
  · norm_num
  change (c + a * (b - c)) / (a * u) - b / u = _
  field_simp
  ring

private theorem representatives (hN : m.lcm n ≠ 0)
    (hT : ∀ f ∈ frames m n A, color f ∈ T)
    (hP : ∀ f ∈ frames m n A, ∀ g ∈ frames m n A, color f = color g →
      offset f - offset g ∈ P) (hf : f ∈ frames m n A) :
    ∃ y, CyclotomicSize (m.lcm n) (2 * T.card - 2) y ∧ offset f - y ∈ P := by
  let R (k : ℕ) (g : ℂ × ℂ) :=
    ∃ y, CyclotomicSize (m.lcm n) (2 * k - 2) y ∧ offset g - y ∈ P
  have mono {k l : ℕ} {g : ℂ × ℂ} (h : k ≤ l) (hg : R k g) : R l g := by
    obtain ⟨y, hy, hm⟩ := hg
    exact ⟨y, hy.mono (by gcongr), hm⟩
  change R T.card f
  by_contra hbad
  have next (k : Fin (T.card + 1)) : ∃ g ∈ frames m n A, R (k.val + 1) g ∧ ¬ R k.val g := by
    by_contra! h
    apply hbad
    clear hbad
    apply mono (show k.val ≤ T.card by omega)
    obtain ⟨i, hi⟩ := hf
    induction hi with
    | one =>
      exact h _ ⟨0, .one⟩ ⟨0, (CyclotomicSize.zero _).mono (by push_cast; linarith), by
        simp [offset]⟩
    | @step i j u b c hpath ht ha ih =>
      obtain ⟨y, hy, hm⟩ := ih
      let g := (Letter.factor j .a * u, c + Letter.factor j .a * (b - c))
      refine h g ⟨_, .step hpath ht ha⟩ ⟨_, (hy.add (increment hN hpath ht)).mono
        (by push_cast; linarith), ?_⟩
      change offset g - (y + (offset g - offset (u, b))) ∈ P
      rwa [show offset g - (y + (offset g - offset (u, b))) = offset (u, b) - y by abel]
  choose x hx hy hz using next
  have hne (k l : Fin (T.card + 1)) (h : k < l) : color (x k) ≠ color (x l) := by
    intro he
    obtain ⟨y, hsize, hm⟩ := mono (show k.val + 1 ≤ l.val from h) (hy k)
    apply hz l
    refine ⟨y, hsize, ?_⟩
    rw [← sub_add_sub_cancel (offset (x l)) (offset (x k)) y]
    exact P.add_mem (hP _ (hx l) _ (hx k) he.symm) hm
  let t : Fin (T.card + 1) → T := fun k ↦ ⟨color (x k), hT _ (hx k)⟩
  have hinj : Function.Injective t := by
    intro k l he
    have h : color (x k) = color (x l) := congrArg Subtype.val he
    exact le_antisymm (le_of_not_gt fun hl ↦ hne l k hl h.symm)
      (le_of_not_gt fun hk ↦ hne k l hk h)
  simpa using Fintype.card_le_of_injective t hinj

/-- Any offset difference in the subspace belongs to its span of short elements.
In particular the result applies across different labels. -/
theorem short_generators (hN : m.lcm n ≠ 0)
    (hT : ∀ f ∈ frames m n A, color f ∈ T)
    (hP : ∀ f ∈ frames m n A, ∀ g ∈ frames m n A, color f = color g →
      offset f - offset g ∈ P) (hf : f ∈ frames m n A) (hg : g ∈ frames m n A)
    (hfg : offset f - offset g ∈ P) :
    offset f - offset g ∈ span ℚ {z ∈ P | CyclotomicSize (m.lcm n) (4 * T.card) z} := by
  let S := {z ∈ P | CyclotomicSize (m.lcm n) (4 * T.card) z}
  have hle : span ℚ S ≤ P := span_le.mpr fun _ h ↦ h.1
  have hpos : (1 : ℝ) ≤ T.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, hT _ hf⟩ : 1 ≤ T.card)
  have rep (x : ℂ × ℂ) (hx : x ∈ frames m n A) :
      ∃ y, CyclotomicSize (m.lcm n) (2 * T.card - 2) y ∧ offset x - y ∈ span ℚ S := by
    obtain ⟨i, hi⟩ := hx
    induction hi with
    | one => exact ⟨0, (CyclotomicSize.zero _).mono (by linarith), by simp [offset]⟩
    | @step i j u b c hp ht ha ih =>
      let x := (Letter.factor j .a * u, c + Letter.factor j .a * (b - c))
      obtain ⟨y, hy, hmy⟩ := ih
      obtain ⟨t, ht', hmt⟩ := representatives hN hT hP (f := x) ⟨_, .step hp ht ha⟩
      refine ⟨t, ht', ?_⟩
      let z := y + (offset x - offset (u, b)) - t
      have he : offset x - t = offset (u, b) - y + z := by unfold z; abel
      have hz : z ∈ S := by
        refine ⟨?_, ((hy.add (increment hN hp ht)).sub ht').mono (by linarith)⟩
        rw [he] at hmt
        exact (P.add_mem_iff_right (hle hmy)).mp hmt
      rw [he]
      exact (span ℚ S).add_mem hmy (subset_span hz)
  obtain ⟨y, hy, hmy⟩ := rep _ hf
  obtain ⟨t, ht, hmt⟩ := rep _ hg
  have h := (span ℚ S).sub_mem hmy hmt
  have he : offset f - offset g = (offset f - y - (offset g - t)) + (y - t) := by abel
  rw [he] at hfg ⊢
  exact (span ℚ S).add_mem h (subset_span ⟨(P.add_mem_iff_right (hle h)).mp hfg,
    (hy.sub ht).mono (by linarith)⟩)

end TDCSG.CriticalRadius.FrameRate

end
