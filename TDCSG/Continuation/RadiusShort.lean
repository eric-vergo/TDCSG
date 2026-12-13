/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AttainmentRecenter
public import TDCSG.Continuation.RadiusLens
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.RepeatWord

/-!
# Short representatives at the secant bound

Every strictly realizable map is the identity, a turn, or a product of two
nonidentity turns about opposite centers. The reduction preserves the entire map.
-/

@[expose] public section

open Metric Set TDCSG.CriticalRadius TDCSG.Family
open scoped Real

namespace TDCSG.Continuation

/-- A power of a global disk turn about a specified center. -/
def DiskTurn (n : ℕ) (c : ℂ) (f : ℂ → ℂ) : Prop :=
  c ∈ ({leftCenter, rightCenter} : Set ℂ) ∧
    ∃ k : ℕ, ∀ z, f z = c + Letter.factor n .a ^ k * (z - c)

/-- The two-block normal form, including its open disk tests. -/
inductive Short (n : ℕ) (r : ℝ) (x : ℂ) : (ℂ → ℂ) → Prop
  | refl : Short n r x id
  | one {c f} : DiskTurn n c f → x ∈ ball c r → Short n r x f
  | two {c d f g} : DiskTurn n c f → DiskTurn n d g → c ≠ d → f ≠ id → g ≠ id →
      x ∈ ball c r → f x ∈ ball d r → Short n r x (g ∘ f)

variable {n : ℕ} {r : ℝ} {x c d : ℂ} {f g : ℂ → ℂ}

namespace DiskTurn

theorem letter (hn : 5 ≤ n) (l : Letter) : DiskTurn n l.center (l.glob n) := by
  have he : Letter.factor n .a ^ (n - 1) = Letter.factor n .aInv := by
    apply mul_left_cancel₀ (show Letter.factor n .a ≠ 0 from
      norm_ne_zero_iff.mp ((Letter.norm_factor n .a).trans_ne one_ne_zero))
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    change Complex.exp _ ^ n = Complex.exp _ * Complex.exp _
    rw [exp_rotationAngle_pow_self (by omega), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨by cases l <;> simp [Letter.center], ?_⟩
  cases l
  · exact ⟨1, by simp [Letter.glob]⟩
  · exact ⟨n - 1, by simp [Letter.glob, he]⟩
  · exact ⟨1, fun z ↦ by rw [pow_one]; rfl⟩
  · exact ⟨n - 1, fun z ↦ by rw [he]; rfl⟩

theorem comp (hf : DiskTurn n c f) (hg : DiskTurn n c g) : DiskTurn n c (g ∘ f) := by
  obtain ⟨hc, k, hk⟩ := hf
  obtain ⟨-, j, hj⟩ := hg
  refine ⟨hc, j + k, fun z ↦ ?_⟩
  rw [Function.comp_apply, hj, hk, add_sub_cancel_left, pow_add, mul_assoc]

theorem continuous (hf : DiskTurn n c f) : Continuous f := by
  obtain ⟨-, k, hk⟩ := hf
  rw [funext hk]
  fun_prop

theorem mem_iff (hf : DiskTurn n c f) : f x ∈ ball c r ↔ x ∈ ball c r := by
  obtain ⟨-, k, hk⟩ := hf
  simp [hk, mem_ball, dist_eq_norm, norm_pow, Letter.norm_factor]

theorem strict (hn : 5 ≤ n) (hf : DiskTurn n c f) (hx : x ∈ ball c r) :
    x ∈ strictDomain n r f := by
  obtain ⟨hc, k, hk⟩ := hf
  have ha := (active_iff_reachableFrame (by omega : n ≠ 0)).mpr
    (reachableFrame_rotation_pow hc (mem_closedBall.mpr le_rfl : x ∈ closedBall c (dist x c)) k)
  refine ⟨_, mem_ball.mp hx, ?_⟩
  convert ha using 1
  funext z
  rw [hk]
  ring

theorem excludes (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (hf : DiskTurn n c f) (hne : f ≠ id) (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hcd : c ≠ d) (hx : x ∈ ball c r) (hy : x ∈ ball d r) : f x ∉ ball d r := by
  obtain ⟨hc, k, hk⟩ := hf
  have hdist : dist d c = 2 := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first | exact (hcd rfl).elim | norm_num [dist_eq_norm, leftCenter, rightCenter, ← two_mul]
  rw [hk]
  apply notMem_ball_of_lens_turn hn hr hdist _ _ hx hy
  · rw [pow_right_comm, show Letter.factor n .a ^ n = 1 from
      exp_rotationAngle_pow_self (by omega), one_pow]
  · intro he
    apply hne
    funext z
    simp [hk, he]

end DiskTurn

namespace Short

theorem strict (hn : 5 ≤ n) (h : Short n r x f) : x ∈ strictDomain n r f := by
  cases h with
  | refl => exact ⟨r - 1, by linarith, [], rfl, trivial⟩
  | one hf hx => exact hf.strict hn hx
  | two hf hg _ _ _ hx hy => exact strict_comp (hf.strict hn hx) (hg.strict hn hy)

private theorem join (hf : DiskTurn n c f) (hg : DiskTurn n d g)
    (hx : x ∈ ball c r) (hy : f x ∈ ball d r) : Short n r x (g ∘ f) := by
  by_cases he : c = d
  · subst d
    exact .one (hf.comp hg) hx
  by_cases hf' : f = id
  · subst f
    exact .one hg hy
  by_cases hg' : g = id
  · subst g
    exact .one hf hx
  exact .two hf hg he hf' hg' hx hy

private theorem append (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (h : Short n r x f) (hg : DiskTurn n d g) (hy : f x ∈ ball d r) :
    Short n r x (g ∘ f) := by
  cases h with
  | refl => exact .one hg hy
  | one hf hx => exact join hf hg hx hy
  | @two c e a b ha hb hce _ hb' hx hz =>
    have he : e = d := by
      by_contra hed
      have hcd : c = d := by
        have h := ha.1
        have hx27 := hb.1
        have hx27x27 := hg.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h hx27 hx27x27
        grind
      subst d
      exact hb.excludes hn hr hb' ha.1 hce.symm hz (ha.mem_iff.mpr hx) hy
    subst d
    exact join (f := a) (g := g ∘ b) ha (hb.comp hg) hx hz

end Short

theorem strictDomain_iff_short (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹) :
    x ∈ strictDomain n r f ↔ Short n r x f := by
  refine ⟨?_, Short.strict hn⟩
  rintro ⟨s, hs, w, rfl, hw⟩
  induction w using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton w l ih =>
    obtain ⟨hp, hl⟩ := wordValid_snoc_self_iff.mp hw
    rw [show globalWord n (w ++ [l]) = l.glob n ∘ globalWord n w from
      funext (globalWord_append n w [l])]
    exact (ih hp).append hn hr (.letter hn l) (closedBall_subset_ball hs hl)

end TDCSG.Continuation

end
