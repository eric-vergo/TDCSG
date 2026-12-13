/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RecurrentRay
import TDCSG.CriticalRadius.SyncReach
import TDCSG.ForMathlib.LagDisplacements

/-!
# Tripods in a switch-ray limit

A second ray meeting arbitrarily far along a first ray gives a tripod if its remaining
tail avoids the first ray. Finite displacement sets preserve this separation when
passing to a limit with an infinite past.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

/-- A two-sided limiting switch path and a limiting ray leaving it at the root. -/
def HasSwitchTripod (a c : ℕ → ℂ) : Prop :=
  ∃ (x : ℤ → ℂ × ℂ) (e f : ℕ → ℂ),
    (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
    IsSwitchRayLimit a c e f ∧ x 0 = (e 0, f 0) ∧
    ∀ (t : ℤ) (k : ℕ), 0 < k → x t ≠ (e k, f k)

/-- A two-sided walk is injective if every forward tail is a switch ray. -/
theorem IsSwitchRay.injective_of_two_sided {x : ℤ → ℂ × ℂ}
    (hx : ∀ j : ℤ, IsSwitchRay n r p (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) :
    Function.Injective x := by
  intro t u htu
  let s := min t u
  have hst : s ≤ t := min_le_left _ _
  have hsu : s ≤ u := min_le_right _ _
  have hit : s + ((t - s).toNat : ℤ) = t := by omega
  have hiu : s + ((u - s).toNat : ℤ) = u := by omega
  have heq : (t - s).toNat = (u - s).toNat :=
    (hx s).injective (by simpa only [hit, hiu] using htu)
  omega

/-- Reading the past of a two-sided switch ray in reverse gives a switch ray. -/
theorem IsSwitchRay.reverse_of_two_sided {x : ℤ → ℂ × ℂ}
    (hx : ∀ j : ℤ, IsSwitchRay n r p (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) :
    IsSwitchRay n r p (fun i ↦ (x (-(i : ℤ))).1) (fun i ↦ (x (-(i : ℤ))).2) := by
  have hxinj := IsSwitchRay.injective_of_two_sided hx
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have heq : -(i : ℤ) = -(j : ℤ) := hxinj hij
    omega
  · simpa only [Nat.cast_zero, add_zero] using
      (hx (-(i : ℤ))).center 0
  · simpa only [Nat.cast_zero, add_zero] using
      (hx (-(i : ℤ))).active 0
  · obtain ⟨k, hk⟩ := (hx (-((i + 1 : ℕ) : ℤ))).step 0
    have hincr : -((i + 1 : ℕ) : ℤ) + (1 : ℕ) = -(i : ℤ) := by omega
    simp only [Nat.zero_add, Nat.cast_zero, add_zero, hincr] at hk
    exact ⟨k, by linear_combination -hk⟩

private theorem IsSwitchRayLimit.shifted {b d : ℕ → ℂ} (hl : IsSwitchRayLimit a c b d)
    (j : ℕ) : IsSwitchRayLimit a c (fun i ↦ b (j + i)) (fun i ↦ d (j + i)) := by
  intro N
  let shift (x : ℕ → ℂ × ℂ) (i : ℕ) := x (j + i)
  have hmap : MapsTo shift (switchRayShift a c '' Ici N) (switchRayShift a c '' Ici N) := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨i + j, hi.trans (Nat.le_add_right _ _), ?_⟩
    funext k
    simp only [shift, switchRayShift, Nat.add_assoc]
  exact hmap.closure (continuous_pi fun _ ↦ continuous_apply _) (hl N)

private theorem IsSwitchRayLimit.mem_lagDisplacements {b d : ℕ → ℂ}
    (hl : IsSwitchRayLimit a c b d) (h : IsSwitchRay n r p a c) (i m : ℕ) :
    b (i + m) - b i ∈ lagDisplacements a m := by
  obtain ⟨j, -, v, -, hj⟩ := hl.exists_block h.order_ne_zero h i m 0 one_pos
  have hzero := (hj 0 (Nat.zero_le _)).1
  simp only [Nat.add_zero] at hzero
  refine ⟨j, ?_⟩
  change a (j + m) - a j = b (i + m) - b i
  rw [(hj m le_rfl).1, hzero, add_sub_add_right_eq_sub]

/-- The possible displacements and destination labels at a fixed signed lag. -/
private def relativeStates (a : ℕ → ℂ) (t : ℤ) : Set (ℂ × ℂ) :=
  (lagDisplacements a t.toNat ∪ Neg.neg '' lagDisplacements a (-t).toNat) ×ˢ
    ({leftCenter, rightCenter} : Set ℂ)

private theorem IsSwitchRay.finite_relativeStates (h : IsSwitchRay n r p a c) (t : ℤ) :
    (relativeStates a t).Finite := by
  have hf := finite_lagDisplacements
    (finite_range_switch_displacement h.order_ne_zero h.center h.step)
  exact ((hf t.toNat).union ((hf (-t).toNat).image _)).prod
    ((finite_singleton rightCenter).insert leftCenter)

private theorem IsSwitchRayLimit.mem_relativeStates {b d : ℕ → ℂ}
    (hl : IsSwitchRayLimit a c b d) (h : IsSwitchRay n r p a c) (i j : ℕ) :
    (b j - b i, d j) ∈ relativeStates a ((j : ℤ) - i) := by
  refine ⟨?_, (hl.isSwitchRay h.order_ne_zero h).center j⟩
  rcases le_total i j with hij | hji
  · left
    simpa only [show i + ((j : ℤ) - i).toNat = j by omega] using
      hl.mem_lagDisplacements h i ((j : ℤ) - i).toNat
  · right
    refine ⟨b i - b j, ?_, neg_sub _ _⟩
    simpa only [show j + (-((j : ℤ) - i)).toNat = i by omega] using
      hl.mem_lagDisplacements h j (-((j : ℤ) - i)).toNat

/-- A joining point arbitrarily far into one limiting ray yields a two-sided limiting
path, with the other ray leaving it at the joining point. -/
theorem IsSwitchRay.exists_tripod_of_long_arms (h : IsSwitchRay n r p a c)
    (harms : ∀ L : ℕ, ∃ (b d e f : ℕ → ℂ) (i j : ℕ),
      IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e f ∧ L ≤ i ∧
      (b i, d i) = (e j, f j) ∧ ∀ t k : ℕ, j < k → (b t, d t) ≠ (e k, f k)) :
    HasSwitchTripod a c := by
  classical
  choose b d e f i j hb he hi hroot havoid using harms
  let X (L : ℕ) (t : ℤ) : ℂ × ℂ :=
    (b L ((i L : ℤ) + t).toNat, d L ((i L : ℤ) + t).toNat)
  let Y (L : ℕ) := switchRayShift (e L) (f L) (j L)
  let D := closedBall p r ×ˢ ({leftCenter, rightCenter} : Set ℂ)
  have hD : IsCompact D := (isCompact_closedBall p r).prod
    ((finite_singleton rightCenter).insert leftCenter).isCompact
  have hmem {u v : ℕ → ℂ} (hu : IsSwitchRayLimit a c u v) (m : ℕ) : (u m, v m) ∈ D := by
    have hray := hu.isSwitchRay h.order_ne_zero h
    exact ⟨(dist_comm _ _).trans_le (hray.active _), hray.center _⟩
  obtain ⟨⟨x, y⟩, -, φ, hφ, hxy⟩ :=
    ((isCompact_univ_pi fun _ : ℤ ↦ hD).prod (isCompact_univ_pi fun _ : ℕ ↦ hD)).tendsto_subseq
      (x := fun L ↦ (X L, Y L)) (fun L ↦ ⟨fun _ _ ↦ hmem (hb L) _, fun _ _ ↦ hmem (he L) _⟩)
  have hx : Tendsto (X ∘ φ) atTop (𝓝 x) := hxy.fst_nhds
  have hy : Tendsto (Y ∘ φ) atTop (𝓝 y) := hxy.snd_nhds
  have hxlim (s : ℤ) : IsSwitchRayLimit a c
      (fun u ↦ (x (s + u)).1) (fun u ↦ (x (s + u)).2) := by
    intro N
    have htail : Tendsto (fun q (u : ℕ) ↦ X (φ q) (s + u)) atTop (𝓝 fun u ↦ x (s + u)) :=
      tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mp hx (s + u)
    refine isClosed_closure.mem_of_tendsto htail ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop s.natAbs] with q hq
    have hiq := hi (φ q)
    have hindex (u : ℕ) : ((i (φ q) : ℤ) + s).toNat + u =
        ((i (φ q) : ℤ) + (s + u)).toNat := by omega
    simpa only [X, hindex] using ((hb (φ q)).shifted ((i (φ q) : ℤ) + s).toNat) N
  have hylim : IsSwitchRayLimit a c (fun u ↦ (y u).1) (fun u ↦ (y u).2) := by
    intro N
    exact isClosed_closure.mem_of_tendsto hy
      (.of_forall fun q ↦ ((he (φ q)).shifted (j (φ q))) N)
  have hroot' (L : ℕ) : X L 0 = Y L 0 := by
    simpa only [X, Y, switchRayShift, Int.add_zero, Int.toNat_natCast, Nat.add_zero] using hroot L
  have hzero : x 0 = y 0 := tendsto_nhds_unique_of_forall (tendsto_pi_nhds.mp hx 0)
    (tendsto_pi_nhds.mp hy 0) fun q ↦ hroot' (φ q)
  refine ⟨x, fun u ↦ (y u).1, fun u ↦ (y u).2, hxlim, hylim, hzero, ?_⟩
  intro t k hk
  let relative (u v : ℂ × ℂ) : ℂ × ℂ := (v.1 - u.1, v.2)
  have hxt : Tendsto (fun q ↦ relative (X (φ q) 0) (X (φ q) t)) atTop (𝓝 (relative (x 0) (x t))) :=
    ((tendsto_pi_nhds.mp hx t).fst_nhds.sub (tendsto_pi_nhds.mp hx 0).fst_nhds).prodMk_nhds
      (tendsto_pi_nhds.mp hx t).snd_nhds
  have hyk : Tendsto (fun q ↦ relative (Y (φ q) 0) (Y (φ q) k)) atTop (𝓝 (relative (y 0) (y k))) :=
    ((tendsto_pi_nhds.mp hy k).fst_nhds.sub (tendsto_pi_nhds.mp hy 0).fst_nhds).prodMk_nhds
      (tendsto_pi_nhds.mp hy k).snd_nhds
  have hne : (relative (x 0) (x t), relative (y 0) (y k)) ∈
      (relativeStates a t ×ˢ relativeStates a (k : ℤ)) \ diagonal (ℂ × ℂ) := by
    have hfinite := ((h.finite_relativeStates t).prod (h.finite_relativeStates k)).sdiff
      (t := diagonal (ℂ × ℂ))
    refine hfinite.isClosed.mem_of_tendsto (hxt.prodMk_nhds hyk) ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop t.natAbs] with q hq
    have hiq := hi (φ q)
    have hindex : (((i (φ q) : ℤ) + t).toNat : ℤ) - i (φ q) = t := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [relative, X, Int.add_zero, Int.toNat_natCast, hindex] using
        (hb (φ q)).mem_relativeStates h (i (φ q)) ((i (φ q) : ℤ) + t).toNat
    · simpa only [relative, Y, switchRayShift, Nat.add_zero,
        show ((j (φ q) + k : ℕ) : ℤ) - (j (φ q) : ℤ) = (k : ℤ) by omega] using
        (he (φ q)).mem_relativeStates h (j (φ q)) (j (φ q) + k)
    · intro heq
      change relative (X (φ q) 0) (X (φ q) t) = relative (Y (φ q) 0) (Y (φ q) k) at heq
      rw [← hroot' (φ q)] at heq
      obtain ⟨hpos, hlabel⟩ := Prod.mk.inj heq
      have hstate : X (φ q) t = Y (φ q) k :=
        Prod.ext (sub_left_inj.mp hpos) hlabel
      exact havoid (φ q) _ _ (by omega) hstate
  intro heq
  apply hne.2
  change relative (x 0) (x t) = relative (y 0) (y k)
  rw [hzero, show x t = y k from heq]

end TDCSG.CriticalRadius
