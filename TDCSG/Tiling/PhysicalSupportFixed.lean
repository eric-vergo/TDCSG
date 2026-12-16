/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PhysicalSupport
import TDCSG.Finiteness

/-!
# Copy counts at a fixed physical radius

Outside the crystallographic orders a single sequence of addresses per bit
and eight fixed shifts work for all finite prefixes. A positive minimum
spacing always bounds the number of copies.
-/

public section

open Metric Set TDCSG.Tiling.TripleCode

namespace TDCSG.Tiling.PhysicalSupport

variable {m n c : ℕ} {r δ : ℝ}

/-- For a finite disk group each address needs a distinct group element. -/
theorem Realizes.card_le {u : Addr c → ℂ} {x : (Fin 3 → Bool) → ℂ}
    (h : Realizes m n c r u x) [Finite (GG m n r r)] :
    3 * c ≤ Nat.card (GG m n r r) := by
  have horbit (j : Addr c) : ∃ g : GG m n r r, g.val 0 = u j := by
    obtain ⟨g, hg, he⟩ := h.address_mem j
    exact ⟨⟨g, hg⟩, he⟩
  choose g hg using horbit
  have hi : Function.Injective g := by
    intro i j hij
    apply h.addresses
    rw [← hg, hij, hg]
  simpa [Addr, Nat.card_prod] using Nat.card_le_card_of_injective g hi

private theorem noncrystallographic
    (h : ∀ c : ℕ, 0 < c → ∃ u x, Realizes m n c r u x) :
    m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  intro hl
  have := finite_GG hl r r
  obtain ⟨_, _, hbig⟩ := h (Nat.card (GG m n r r) + 1) (by omega)
  have hb := hbig.card_le
  omega

/-- All positive finite prefixes can share both the addresses and the shifts
exactly for noncrystallographic orders at these radii. -/
theorem prefixes_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 680 ≤ r) :
    (∃ (u : Fin 3 × ℕ → ℂ) (x : (Fin 3 → Bool) → ℂ), Function.Injective u ∧
      ∀ c : ℕ, 0 < c → Realizes m n c r (fun j ↦ u (j.1, j.2.val)) x) ↔
    m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  constructor
  · rintro ⟨u, x, _, h⟩
    exact noncrystallographic fun c hc ↦ ⟨_, _, h c hc⟩
  intro hl
  obtain ⟨L, net, ⟨d, hd, hd'⟩, inner⟩ := infinite_offsets (r := r) hm hn hl
  obtain ⟨u, x, hi, hu, hx, ht⟩ := positions_of_offsets (by norm_num : (1 : ℝ) < 44)
    (by norm_num : (0 : ℝ) ≤ 8) (by linarith) net hd hd' inner
  refine ⟨u, x, hi, fun c hc ↦ Realizes.of_positions hc (by linarith) ?_
    (fun j ↦ hu _) hx (fun p j ↦ ht p _)⟩
  intro i j he
  have he' := Prod.mk.inj (hi he)
  exact Prod.ext he'.1 (Fin.ext he'.2)

/-- Even if the lists are allowed to depend on the count, the same
arithmetic condition is necessary and sufficient. -/
theorem all_copies_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 680 ≤ r) :
    (∀ c : ℕ, 0 < c → ∃ u x, Realizes m n c r u x) ↔
    m.lcm n ∉ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  refine ⟨noncrystallographic, fun hl ↦ ?_⟩
  obtain ⟨u, x, _, h⟩ := (prefixes_iff hm hn hr).mpr hl
  exact fun c hc ↦ ⟨_, _, h c hc⟩

/-- Spacing even the copies of just the first bit by a fixed positive
distance imposes a finite bound uniform in both rotation orders. -/
theorem spacing_bound (hr : 1 ≤ r) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m n c u x, Realizes m n c r u x →
      (∀ i j : Fin c, i ≠ j → δ ≤ dist (u (0, i)) (u (0, j))) → c ≤ N := by
  obtain ⟨T, -, hT, hcover⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 + r)).finite_cover_balls (half_pos hδ)
  have := hT.to_subtype
  refine ⟨Nat.card T, fun m n c u x h hsep ↦ ?_⟩
  have near (i : Fin c) : ∃ z : T, dist (u (0, i)) z.val < δ / 2 := by
    have hi : u (0, i) ∈ closedBall (0 : ℂ) (1 + r) := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_le hr (h.address_mem _)
    obtain ⟨z, hz, hnear⟩ := mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨z, hz⟩, mem_ball.mp hnear⟩
  choose f hf using near
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := hf i
    rw [hij] at hi
    linarith [hf j, hsep i j hne, dist_triangle_right (u (0, i)) (u (0, j)) (f j).val]
  simpa using Nat.card_le_card_of_injective f hinj

end TDCSG.Tiling.PhysicalSupport
