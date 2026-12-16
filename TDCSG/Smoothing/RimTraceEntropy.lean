/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimTrace

/-!
# Exact entropy per two-block word on the full two-sided rim
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h ε : ℝ} {n m : ℕ}

private theorem eq_of_close {p q : Itinerary} {j : ℤ}
    (hd : dist (p.val j) (q.val j) < 1) : p.val j = q.val j := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Int.dist_eq] at hd
  apply Prod.ext
  · rcases (abs_eq (by norm_num)).mp (p.property j).abs_sign with a | a <;>
      rcases (abs_eq (by norm_num)).mp (q.property j).abs_sign with b | b <;>
      rw [a, b] at hd ⊢ <;> norm_num at hd
  · have he : |(p.val j).2 - (q.val j).2| < 1 := by exact_mod_cast hd.2
    have := abs_lt.mp he
    omega

/-- A single physical resolution suffices for the two successive outgoing labels. -/
theorem mark_scale (hh : 0 < h) (hs : h ≤ 1 / 100) (e : Itinerary ≃ₜ layer h) :
    ∃ δ > 0, ∀ p q : Itinerary, dist (e p).val (e q).val < δ →
      mark p 0 = mark q 0 ∧ mark p 1 = mark q 1 := by
  let : CompactSpace (layer h) := isCompact_iff_compactSpace.mp (compact_layer hh hs)
  have hc (j : ℤ) : Continuous (fun z : layer h ↦ (e.symm z).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous
      ((hc 0).prodMk ((hc 1).prodMk (hc 2)))) 1 (by norm_num)
  refine ⟨δ, hδ, fun p q hp ↦ ?_⟩
  have hu := hd (a := e p) (b := e q) hp
  simp only [e.symm_apply_apply] at hu
  rw [Prod.dist_eq, max_lt_iff] at hu
  have hv := hu.2
  rw [Prod.dist_eq, max_lt_iff] at hv
  have h₀ := eq_of_close hu.1
  have h₁ := eq_of_close hv.1
  have h₂ := eq_of_close hv.2
  norm_num [mark, h₀, h₁, h₂]

theorem block_surjective (k : ℕ) : Function.Surjective (fun p ↦ block p 0 k) := by
  intro w
  let c (j : ℤ) : Option Bool := if hj : j.toNat < k then w ⟨_, hj⟩ else none
  obtain ⟨p, _, he⟩ := exists_mark (show |(1 : ℝ)| = 1 by norm_num) c
  refine ⟨p, ?_⟩
  funext i
  simp [block, he, c, i.isLt]

/-- Separated orbit segments at a fixed positive scale, one per ternary block. -/
theorem separated_layer (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) :
    ∃ ε > 0, ∀ m : ℕ, ∃ A : Finset ℂ, A.card = 9 ^ m ∧
      IsDynNetIn (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} m A := by
  classical
  obtain ⟨e, he⟩ := conjugacy_word hh hs hn
  obtain ⟨δ, hδ, hd⟩ := mark_scale hh hs e
  refine ⟨δ / 2, by positivity, fun m ↦ ?_⟩
  choose p hp using block_surjective (2 * m)
  let f (w : Block (2 * m)) := (e (p w)).val
  have hf : Function.Injective f := fun w v eq ↦ by
    have h : p w = p v := e.injective (Subtype.ext eq)
    exact (hp w).symm.trans (h ▸ hp v)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hf, Block, pow_mul]
  · intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e (p w)).property
  · intro x hx y hy hne
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    apply disjoint_left.mpr
    intro z hz hz'
    rw [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage] at hz hz'
    apply hne
    apply congrArg f
    rw [← hp w, ← hp v]
    funext i
    let l := i.val / 2
    have hl : l < m := by unfold l; omega
    have hx : dist ((word 1 n h)^[l] (f w)) ((word 1 n h)^[l] z) < δ / 2 := hz l hl
    have hy : dist ((word 1 n h)^[l] (f v)) ((word 1 n h)^[l] z) < δ / 2 := hz' l hl
    have hu : dist ((word 1 n h)^[l] (f w)) ((word 1 n h)^[l] (f v)) < δ :=
      (dist_triangle_right _ _ _).trans_lt (by linarith)
    unfold f at hu
    rw [he, he] at hu
    have heq := hd _ _ hu
    simp only [mark_shift] at heq
    simp only [block, zero_add]
    rcases show (i.val : ℤ) = 0 + ↑(2 * l) ∨ (i.val : ℤ) = 1 + ↑(2 * l) by
      unfold l
      omega with h₀ | h₁
    · rw [h₀]
      exact heq.1
    · rw [h₁]
      exact heq.2

/-- Compactness gives a uniform reading window for any requested resolution. -/
theorem window_scale (hh : 0 < h) (hs : h ≤ 1 / 100) (e : Itinerary ≃ₜ layer h)
    (hε : 0 < ε) :
    ∃ r : ℕ, ∀ p q : Itinerary, (∀ j : ℤ, -↑r ≤ j → j ≤ r → p.val j = q.val j) →
      dist (e p).val (e q).val < ε := by
  let : CompactSpace (layer h) := isCompact_iff_compactSpace.mp (compact_layer hh hs)
  let : CompactSpace Itinerary := e.symm.compactSpace
  let C (r : ℕ) : Set (Itinerary × Itinerary) :=
    {x | ε ≤ dist (e x.1).val (e x.2).val ∧
      ∀ j : ℤ, -↑r ≤ j → j ≤ r → x.1.val j = x.2.val j}
  have hc (r : ℕ) : IsClosed (C r) := by
    unfold C
    rw [ofPred_and]
    apply IsClosed.inter
    · exact isClosed_le continuous_const
        ((continuous_subtype_val.comp (e.continuous.comp continuous_fst)).dist
          (continuous_subtype_val.comp (e.continuous.comp continuous_snd)))
    · simp only [ofPred_forall]
      refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  by_contra! h
  have hne (r : ℕ) : (C r).Nonempty := by
    obtain ⟨p, q, he, hd⟩ := h r
    exact ⟨⟨p, q⟩, hd, he⟩
  have hd (r : ℕ) : C (r + 1) ⊆ C r :=
    fun _ hx ↦ ⟨hx.1, fun j hl hu ↦ hx.2 j (by omega) (by omega)⟩
  obtain ⟨⟨p, q⟩, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hd hne (hc 0).isCompact hc
  have hq : p = q := Subtype.ext (funext fun j ↦
    (mem_iInter.mp hp j.natAbs).2 j (by omega) (by omega))
  have : ε ≤ dist (e p).val (e q).val := (mem_iInter.mp hp 0).1
  rw [hq, dist_self] at this
  exact hε.not_ge this

/-- At each scale, at most a constant times nine to the number of words
suffices to shadow every starting site for that many steps. -/
theorem spanning_layer (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) (hε : 0 < ε) :
    ∃ r : ℕ, ∀ m : ℕ, ∃ A : Finset ℂ, A.card ≤ 2 * 9 ^ r * 9 ^ m ∧
      IsDynCoverOf (word 1 n h) (layer h) {p | dist p.1 p.2 < ε} m A := by
  classical
  obtain ⟨e, he⟩ := conjugacy_word hh hs hn
  obtain ⟨r, hr⟩ := window_scale hh hs e hε
  refine ⟨r, fun m ↦ ?_⟩
  let B := Bool × Block (2 * (r + m))
  let u (p : Itinerary) : B := (upper p (-r), block p (-r) (2 * (r + m)))
  obtain ⟨p₀, _, _⟩ := exists_mark (show |(1 : ℝ)| = 1 by norm_num) (fun _ ↦ none)
  let : Nonempty Itinerary := ⟨p₀⟩
  let f (b : B) : ℂ := e (Function.invFun u b)
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, ?_⟩
  · simp [B, Block, pow_mul, pow_add, mul_assoc]
  intro z hz
  let p := e.symm ⟨z, hz⟩
  let q := Function.invFun u (u p)
  have hu : u q = u p := Function.invFun_eq ⟨p, rfl⟩
  have hu' : upper p (-r) = upper q (-r) := congrArg Prod.fst hu.symm
  have h₀ : (p.val (-r)).1 = (q.val (-r)).1 := by
    rw [sign_of_upper p, sign_of_upper q, hu']
  have hb : block p (-r) (2 * (r + m)) = block q (-r) (2 * (r + m)) :=
    congrArg Prod.snd hu.symm
  refine ⟨f (u p), Finset.mem_image.mpr ⟨u p, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [mem_dynEntourage]
  intro i hi
  change dist ((word 1 n h)^[i] z) ((word 1 n h)^[i] (e q)) < ε
  have hz' : z = (e p).val := by simp [p]
  rw [hz', he, he]
  apply hr
  intro j hl hu
  rw [shift_apply, shift_apply]
  let l := (j + ↑(2 * i) + r).toNat
  have hidx : j + ↑(2 * i) = -(r : ℤ) + l := by unfold l; omega
  rw [hidx]
  exact eq_on_block h₀ hb l (by unfold l; omega)

/-- Topological entropy per full word, computed on the physical two-sided layer. -/
theorem entropy_layer (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) :
    coverEntropy (word 1 n h) (layer h) = ENNReal.log 9 := by
  apply le_antisymm
  · rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
    refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨r, hr⟩ := spanning_layer hh hs hn hε
    rw [← ExpGrowth.expGrowthSup_pow]
    refine ExpGrowth.expGrowthSup_le_of_eventually_le
      (b := 2 * 9 ^ r) (by finiteness) (Filter.Eventually.of_forall fun m ↦ ?_)
    obtain ⟨A, hc, hA⟩ := hr m
    refine (ENat.toENNReal_mono hA.coverMincard_le_card).trans ?_
    simpa using (show (A.card : ENNReal) ≤ 2 * 9 ^ r * 9 ^ m by exact_mod_cast hc)
  · obtain ⟨ε, hε, h⟩ := separated_layer hh hs hn
    refine le_trans ?_ (netEntropyEntourage_le_coverEntropy _ _ (Metric.dist_mem_uniformity hε))
    rw [← ExpGrowth.expGrowthSup_pow]
    apply ExpGrowth.expGrowthSup_monotone
    intro m
    obtain ⟨A, hc, hA⟩ := h m
    simpa [hc] using ENat.toENNReal_mono hA.card_le_netMaxcard

end

end TDCSG.Smoothing.Horseshoe.Rim
