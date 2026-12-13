/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.ShiftWord
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.Family.RepeatWord

/-!
# Translation words certifying infinite orbits

One word can trace every frame of a tile before making a small translation.
Any seed where all its letters are active admits the same tile, so its orbit
is infinite after the radius increases by the tile's margin.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Family

private def wordLoops : List (List Letter) → List Letter
  | [] => []
  | w :: ws => (w ++ w.reverse.map inverseLetter) ++ wordLoops ws

private theorem globalWord_wordLoops (n : ℕ) (ws : List (List Letter)) (p : ℂ) :
    globalWord n (wordLoops ws) p = p := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [wordLoops, globalWord_append, globalWord_reverse_inverse, ih]

private theorem wordValid_wordLoops_self_iff {n : ℕ} {r : ℝ} {ws : List (List Letter)} {p : ℂ} :
    WordValid n r (wordLoops ws) p p ↔ ∀ w ∈ ws, WordValid n r w p p := by
  induction ws with
  | nil => simp [wordLoops, WordValid]
  | cons w ws ih =>
    simp only [wordLoops, wordValid_append_iff, globalWord_append, globalWord_reverse_inverse,
      ih, List.forall_mem_cons]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, wordValid_reverse_inverse h.1⟩, h.2⟩⟩

/-- An infinite group admits an arbitrarily small active translation word carrying a frame tile.
At any point where the word is valid, the tile certifies an infinite orbit after an increase of
at most four times the displacement bound. -/
theorem exists_translation_word_with_tile {n : ℕ} {r : ℝ} (hr : Infinite (GG n n r r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p v : ℂ) (w : List Letter), v ≠ 0 ∧ ‖v‖ < ε ∧ WordValid n (r + ε) w p p ∧
      (∀ z, globalWord n w z = z + v) ∧
      ∀ {s : ℝ} {q : ℂ}, WordValid n s w q q → (orbit n n (s + 4 * ε) (s + 4 * ε) q).Infinite := by
  classical
  have hn := order_ne_zero_of_nonempty (n := n) ⟨r, hr⟩
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 hr
  obtain ⟨v, w, d, ht, hv, hw⟩ := exists_frameTile_of_infinite_orbit hn hp hε
  let shifts : Fin 3 → ℂ := ![v, w, d]
  have hshifts (i : Fin 3) : FrameShift n r p (shifts i) := by
    fin_cases i
    · exact ht.shift_v
    · exact ht.shift_w
    · exact ht.shift_d
  choose u b hf hg using hshifts
  choose f hfv hfg hfr using fun i ↦ exists_word_of_reachableFrame (hf i)
  choose g hgv hgg hgr using fun i ↦ exists_word_of_reachableFrame (hg i)
  let ws := [f 0, g 0, f 1, g 1, f 2, g 2]
  have hall (l) (hl : l ∈ ws) : WordValid n r l p p := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hfv 0, hgv 0, hfv 1, hgv 1, hfv 2, hgv 2]
  have hsmall : ∃ i : Fin 3, shifts i ≠ 0 ∧ ‖shifts i‖ < ε := by
    by_cases hvz : v = 0
    · refine ⟨1, fun hwz ↦ ?_, hw⟩
      change w = 0 at hwz
      obtain ⟨α, β, _, _, hd⟩ := ht.exists_smul_add_smul
      have hdz : d = 0 := by simpa [hvz, hwz] using hd
      exact ht.nat_smul_ne 1 one_pos 0 0 (by simp [hdz, hvz, hwz])
    · exact ⟨0, hvz, hv⟩
  obtain ⟨i, hine, hilt⟩ := hsmall
  have he (z : ℂ) : globalWord n (g i) z = globalWord n (f i) (z + shifts i) := by
    rw [hgg, hfg]
    ring
  refine ⟨p, shifts i, wordLoops ws ++ (g i ++ (f i).reverse.map inverseLetter), hine, hilt,
    ?_, ?_, ?_⟩
  · have hrε : r ≤ r + ε := le_add_of_nonneg_right hε.le
    have hloop : WordValid n (r + ε) (wordLoops ws) p p :=
      (wordValid_wordLoops_self_iff.2 hall).mono hrε
    refine (wordValid_append_iff _ _ _).2 ⟨hloop, ?_⟩
    rw [globalWord_wordLoops]
    refine (wordValid_append_iff _ _ _).2 ⟨(hgv i).mono hrε, ?_⟩
    rw [he p]
    exact wordValid_reverse_inverse ((wordValid_add (v := shifts i) (hfv i)).mono (by linarith))
  · intro z
    rw [globalWord_append, globalWord_wordLoops, globalWord_append, he z,
      globalWord_reverse_inverse]
  · intro s q hq
    have hprefix := ((wordValid_append_iff _ _ _).1 hq).1
    have hwords := wordValid_wordLoops_self_iff.1 hprefix
    have hnew (j : Fin 3) : FrameShift n s q (shifts j) := by
      refine ⟨u j, b j, hfr j s q (hwords _ ?_), hgr j s q (hwords _ ?_)⟩
      · fin_cases j <;> simp [ws]
      · fin_cases j <;> simp [ws]
    have htile : FrameTile n s q v w d :=
      ⟨hnew 0, hnew 1, hnew 2, ht.exists_smul_add_smul, ht.nat_smul_ne⟩
    exact htile.infinite_orbit hn (by linarith)

end TDCSG.Family

end
