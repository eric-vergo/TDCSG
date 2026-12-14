/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.HeightBasic
public import TDCSG.Supercritical.HeightStep

/-!
# Escape from the overlap at equal orders from thirteen on

Choose the projection of the conjugate step opposite to the sign of the
current height. The absolute height then increases in the opposite chart.
-/

public section

open Complex

namespace TDCSG.Supercritical.Height

/-- Every seed of the closed overlap has infinite orbit at radius `1.98`
for every equal order from thirteen on. -/
theorem overlap_le_of_thirteen_le {n : ℕ} (hn : 13 ≤ n) : overlapSuperRadius n n ≤ 1.98 := by
  obtain ⟨k, hk, hr⟩ := exists_embedding hn
  obtain ⟨F, hF⟩ := exists_extension (by omega : 0 < n) hk
  let H := reAddGroupHom.comp F.toAddMonoidHom
  apply overlap_le (by omega) H
  intro S hS y hy hl hh
  have he (u : ℂ) (hu : u ^ n = 1) : H (2 * u - y) = 2 * (u ^ k).re - H y := by
    rw [two_mul, map_sub, map_add, ← two_mul, show H u = (u ^ k).re from congrArg re (hF u hu)]
  rcases le_total (H y) 0 with hy' | hy'
  · obtain ⟨u, hu, h₁, h₂, h₃⟩ := positive_step hn hk hr one_ne_zero hl hh
    rw [one_mul] at h₃
    refine ⟨_, hS y hy u hu h₁ h₂, ?_⟩
    rw [he u hu, abs_of_nonpos hy']
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · obtain ⟨u, hu, h₁, h₂, h₃⟩ := positive_step hn hk hr (neg_ne_zero.mpr one_ne_zero) hl hh
    rw [neg_one_mul, neg_re] at h₃
    refine ⟨_, hS y hy u hu h₁ h₂, ?_⟩
    rw [he u hu, abs_of_nonneg hy']
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end TDCSG.Supercritical.Height
