/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SharedCostTwist
public import TDCSG.Smoothing.SigmoidAccess

/-!
# Shortest common forward words

Count individual twists at the two centers. The pair estimates hold globally and
allow separate controls for repeated letters. A packing argument gives a worst-case
bound for many prescribed outputs, even inside a fixed square.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.SharedCost

noncomputable section

variable (a b : Profile)

/-- Uniform one-letter factor for either center. -/
def gain : ℝ := 1 + max a.shear b.shear

theorem one_lt_gain : 1 < gain a b :=
  lt_add_of_pos_right _ (a.shear_pos.trans_le (le_max_left _ _))

/-- Spell out a sequence of runs in chronological order. -/
def spell (runs : List (Bool × ℕ)) : List Bool :=
  runs.flatMap fun d ↦ List.replicate d.2 d.1

/-- Each run contributes linearly in its own length. -/
def runGain (runs : List (Bool × ℕ)) : ℝ :=
  (runs.map fun d ↦ 1 + (d.2 : ℝ) * (if d.1 then b else a).shear).prod

/-- Both expansion and contraction are bounded by the given factor. -/
def Distortion (F : ℂ → ℂ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ p q, dist (F p) (F q) ≤ K * dist p q ∧ dist p q ≤ K * dist (F p) (F q)

private theorem Distortion.comp {F G : ℂ → ℂ} {K L : ℝ} (hF : Distortion F K)
    (hG : Distortion G L) : Distortion (G ∘ F) (K * L) := by
  refine ⟨mul_pos hF.1 hG.1, fun p q ↦ ?_⟩
  obtain ⟨hf, hf'⟩ := hF.2 p q
  obtain ⟨hg, hg'⟩ := hG.2 (F p) (F q)
  constructor
  · rw [mul_comm K, mul_assoc]
    exact hg.trans (mul_le_mul_of_nonneg_left hf hG.1.le)
  · rw [mul_assoc]
    exact hf'.trans (mul_le_mul_of_nonneg_left hg' hF.1.le)

private theorem Distortion.mono {F : ℂ → ℂ} {K L : ℝ} (h : Distortion F K) (hle : K ≤ L) :
    Distortion F L := by
  refine ⟨h.1.trans_le hle, fun p q ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h.2 p q
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hle dist_nonneg),
    h₂.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

private theorem distortion_id : Distortion id 1 := by
  simp [Distortion]

theorem Profile.iterate_distortion (c : ℂ) (j : ℕ) :
    Distortion ((twist c a.turn)^[j]) (1 + j * a.shear) := by
  have hs := a.shear_pos
  refine ⟨by positivity, fun p q ↦ ⟨a.iterate_bound c j p q, ?_⟩⟩
  let f := fun r ↦ (j : ℝ) * a.turn r
  have hi := a.scaled_bound c (-(j : ℝ)) (twist c f p) (twist c f q)
  rw [show (fun r ↦ -(j : ℝ) * a.turn r) = -f by ext; simp [f], twist_neg_twist,
    twist_neg_twist, abs_neg, Nat.abs_cast] at hi
  simpa only [iterate_twist, twist] using hi

theorem runs_distortion (runs : List (Bool × ℕ)) :
    Distortion (forwardWord a.turn b.turn (spell runs)) (runGain a b runs) := by
  have hrep (d : Bool) (j : ℕ) (p : ℂ) :
      forwardWord a.turn b.turn (List.replicate j d) p =
        (twist (if d then 1 else 0) (if d then b else a).turn)^[j] p := by
    induction j generalizing p with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, Function.iterate_succ_apply]
      cases d <;> exact ih _
  induction runs with
  | nil => exact distortion_id
  | cons d l ih =>
    have he : forwardWord a.turn b.turn (spell (d :: l)) =
        forwardWord a.turn b.turn (spell l) ∘
        (twist (if d.1 then 1 else 0) (if d.1 then b else a).turn)^[d.2] := by
      ext p
      simp only [spell, List.flatMap_cons, forwardWord_append, hrep, Function.comp_apply]
    rw [he]
    exact ((if d.1 then b else a).iterate_distortion _ d.2).comp ih

theorem word_distortion (l : List Bool) :
    Distortion (forwardWord a.turn b.turn l) (gain a b ^ l.length) := by
  induction l with
  | nil =>
    rw [List.length_nil, pow_zero]
    exact distortion_id
  | cons d l ih =>
    rw [List.length_cons, pow_succ']
    have h : Distortion (twist (if d then 1 else 0) (if d then b else a).turn) (gain a b) := by
      apply ((if d then b else a).iterate_distortion _ 1).mono
      simp only [Nat.cast_one, one_mul, gain, add_le_add_iff_left]
      cases d
      · exact le_max_left _ _
      · exact le_max_right _ _
    cases d <;> exact h.comp ih

variable {ι : Type*} {a b : Profile} {z y : ι → ℂ} {ε : ℝ} {l : List Bool}

/-- A single word meets the strict tolerance at every coordinate. -/
def Hits (a b : Profile) (z y : ι → ℂ) (ε : ℝ) (l : List Bool) : Prop :=
  ∀ i, dist (forwardWord a.turn b.turn l (z i)) (y i) < ε

/-- The empty word is allowed. Each letter costs one unit. -/
def Shortest (a b : Profile) (z y : ι → ℂ) (ε : ℝ) (l : List Bool) : Prop :=
  Hits a b z y ε l ∧ ∀ u, Hits a b z y ε u → l.length ≤ u.length

/-- Simultaneous density supplies a finite minimum for every distinct finite input tuple. -/
theorem exists_shortest (a b : Profile) [Finite ι] (hz : Function.Injective z)
    (y : ι → ℂ) (hε : 0 < ε) : ∃ l, Shortest a b z y ε l := by
  classical
  let := Fintype.ofFinite ι
  have hd := denseRange_forwardWord_logistic_sq_radius (R := a.R) (T := b.R)
    a.hs b.hs a.hn b.hn a.hh b.hh hz
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp hd y ε hε
  have hh : Hits a b z y ε w := (dist_pi_lt_iff hε).mp (by rw [dist_comm]; exact hw)
  have hex : ∃ n, ∃ u, Hits a b z y ε u ∧ u.length = n := ⟨w.length, w, hh, rfl⟩
  obtain ⟨u, hu, he⟩ := Nat.find_spec hex
  exact ⟨u, hu, fun v hv ↦ he.le.trans (Nat.find_min' hex ⟨v, hv, rfl⟩)⟩

theorem Hits.pair_of_distortion (h : Hits a b z y ε l) {K : ℝ}
    (hK : Distortion (forwardWord a.turn b.turn l) K) (i k : ι) :
    dist (y i) (y k) < K * dist (z i) (z k) + 2 * ε ∧
      dist (z i) (z k) < K * (dist (y i) (y k) + 2 * ε) := by
  let F := forwardWord a.turn b.turn l
  obtain ⟨hf, hg⟩ := hK.2 (z i) (z k)
  have hi : dist (F (z i)) (y i) < ε := h i
  have hk : dist (F (z k)) (y k) < ε := h k
  constructor
  · exact (dist_triangle4_left (F (z i)) (F (z k)) (y i) (y k)).trans_lt
      (add_lt_add_of_le_of_lt hf (by linarith))
  · refine hg.trans_lt (mul_lt_mul_of_pos_left ?_ hK.1)
    rw [dist_comm] at hi hk
    exact (dist_triangle4_left (y i) (y k) (F (z i)) (F (z k))).trans_lt
      (add_lt_add_right (by linarith) _)

theorem Hits.pair (h : Hits a b z y ε l) (i k : ι) :
    dist (y i) (y k) < gain a b ^ l.length * dist (z i) (z k) + 2 * ε ∧
      dist (z i) (z k) < gain a b ^ l.length * (dist (y i) (y k) + 2 * ε) :=
  h.pair_of_distortion (word_distortion a b l) i k

/-- A lower bound for separating a pair, applicable in particular to every shortest word. -/
theorem Hits.length_gt (h : Hits a b z y ε l) {i k : ι} (hz : z i ≠ z k)
    (hy : 2 * ε < dist (y i) (y k)) :
    Real.log ((dist (y i) (y k) - 2 * ε) / dist (z i) (z k)) / Real.log (gain a b) <
      l.length := by
  have hp := dist_pos.mpr hz
  rw [div_lt_iff₀ (Real.log_pos (one_lt_gain a b)), ← Real.log_pow]
  exact Real.log_lt_log (div_pos (sub_pos.mpr hy) hp)
    ((div_lt_iff₀ hp).mpr (sub_lt_iff_lt_add.mpr (h.pair i k).1))

private theorem card_short {N : ℕ} (s : Finset (List Bool)) (h : ∀ l ∈ s, l.length < N) :
    s.card < 2 ^ N := by
  have hm : MapsTo List.length (s : Set (List Bool)) ↑(Finset.range N) :=
    fun l hl ↦ Finset.mem_range.mpr (h l hl)
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ j ∈ Finset.range N, Fintype.card Bool ^ j :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_length_eq_le
    _ < _ := by
      rw [Fintype.card_bool, Nat.geomSum_eq (le_refl 2)]
      have : 0 < 2 ^ N := by positivity
      omega

/-- If there are at least `2 ^ N` assignments from a separated alphabet, one
assignment needs at least `N` letters. Targets at different coordinates may coincide. -/
theorem exists_long_of_packing (a b : Profile) [Fintype ι] (hz : Function.Injective z)
    (hε : 0 < ε) {α : Type*} [Fintype α] (t : α → ℂ)
    (ht : ∀ i j, i ≠ j → 2 * ε ≤ dist (t i) (t j)) {N : ℕ}
    (hN : 2 ^ N ≤ Fintype.card α ^ Fintype.card ι) :
    ∃ (x : ι → α) (u : List Bool), Shortest a b z (t ∘ x) ε u ∧ N ≤ u.length := by
  classical
  choose w hw using fun x : ι → α ↦ exists_shortest a b hz (t ∘ x) hε
  have hinj : Function.Injective w := by
    intro x y he
    funext i
    by_contra hxy
    have hx : dist (forwardWord a.turn b.turn (w x) (z i)) (t (x i)) < ε := (hw x).1 i
    rw [he, dist_comm] at hx
    have hy : dist (forwardWord a.turn b.turn (w y) (z i)) (t (y i)) < ε := (hw y).1 i
    exact (ht _ _ hxy).not_gt ((dist_triangle _ _ _).trans_lt
      ((add_lt_add hx hy).trans_eq (two_mul ε).symm))
  by_contra! hn
  have hlt := card_short (N := N) (Finset.univ.image w) (by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hn x (w x) (hw x))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun] at hlt
  exact hN.not_gt hlt

/-- The `q × q` grid in the half-open unit square. -/
def grid (q : ℕ) (p : Fin q × Fin q) : ℂ :=
  ⟨p.1.val / (q : ℝ), p.2.val / (q : ℝ)⟩

theorem grid_mem {q : ℕ} (p : Fin q × Fin q) :
    (grid q p).re ∈ Ico (0 : ℝ) 1 ∧ (grid q p).im ∈ Ico (0 : ℝ) 1 := by
  have hc (i : Fin q) : (i.val : ℝ) / q ∈ Ico (0 : ℝ) 1 := by
    have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)⟩
  exact ⟨hc p.1, hc p.2⟩

theorem grid_separated {q : ℕ} (p r : Fin q × Fin q) (hne : p ≠ r) :
    1 / (q : ℝ) ≤ dist (grid q p) (grid q r) := by
  have hc {i j : Fin q} (h : i ≠ j) :
      1 / (q : ℝ) ≤ |i.val / (q : ℝ) - j.val / (q : ℝ)| := by
    rw [← sub_div, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases lt_or_gt_of_ne h with h | h
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      linarith [neg_le_abs ((i.val : ℝ) - j.val)]
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      linarith [le_abs_self ((i.val : ℝ) - j.val)]
  rw [dist_eq_norm]
  by_cases h : p.1 = r.1
  · have h' : p.2 ≠ r.2 := fun he ↦ hne (Prod.ext h he)
    exact (hc h').trans (Complex.abs_im_le_norm (grid q p - grid q r))
  · exact (hc h).trans (Complex.abs_re_le_norm (grid q p - grid q r))

/-- Worst-case length for `m` distinct seeds and dyadic mesh `2⁻ᵈ` is at least `2dm`,
even for targets in the unit square. -/
theorem exists_long_grid (a b : Profile) [Fintype ι] (hz : Function.Injective z)
    (d : ℕ) (hε : 0 < ε) (hd : 2 * ε ≤ 1 / (2 : ℝ) ^ d) :
    ∃ (x : ι → Fin (2 ^ d) × Fin (2 ^ d)) (u : List Bool),
      Shortest a b z (grid (2 ^ d) ∘ x) ε u ∧ 2 * d * Fintype.card ι ≤ u.length := by
  apply exists_long_of_packing a b hz hε
  · intro i j hij
    exact hd.trans (by simpa using grid_separated i j hij)
  · rw [Fintype.card_prod, Fintype.card_fin, two_mul, pow_mul, pow_add]

end

end TDCSG.Smoothing.SharedCost
