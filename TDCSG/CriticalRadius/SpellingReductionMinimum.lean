/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SpellingReductionKernel
public import TDCSG.CriticalRadius.SturmianPlacementMixed
import TDCSG.CriticalRadius.SturmianStrict
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Compactness of near-minimizing mixed spellings

A bound on the number of different prefix frames of arbitrarily close
competitors suffices for an attained algebraic optimum. The families
may prescribe translations, literal turn sums, both, or neither.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.SpellingReduction

open Set Physics.SpinMask Walls.MixedSpelling

variable {m n : ℕ} {r x : ℝ} {w : Bool → Word} {z : ℕ → ℂ}

variable {a : ℝ} {S : Set (Bool → Word)} {L : ℕ}

/-- Some pair in the family works, at some starting phase. -/
def Feasible (m n : ℕ) (a : ℝ) (S : Set (Bool → Word)) (r : ℝ) : Prop :=
  ∃ w ∈ S, ∃ x z, MixedTracks m n r w (bit a x) z

/-- Replacing the two words by reductions stays within the family. -/
def Stable (m n : ℕ) (S : Set (Bool → Word)) : Prop :=
  ∀ w ∈ S, ∀ v : Bool → Word, (∀ b, Reduces m n (w b) (v b)) → v ∈ S

/-- One short pair and one base work at the least radius for every phase. -/
def Optimum (m n : ℕ) (a : ℝ) (S : Set (Bool → Word)) (L : ℕ) : Prop :=
  ∃ w ∈ S, (∀ b, (w b).length < L ∧ Shortest m n (w b)) ∧
    ∃ h : ℂ, h ≠ 0 ∧ (∀ b y, point m n (w b) y = y + (if b then a - 1 else a) • h) ∧
    ∃ c ∈ cyclotomicField (m.lcm n), ∃ R : ℝ, IsAlgebraic ℚ R ∧
      (R : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) ∧
      (∀ x, MixedTracks m n R w (bit a x) (fun i ↦ c + site h a x i)) ∧
      ∀ x r, R ≤ r ↔ ∃ v ∈ S, ∃ z, MixedTracks m n r v (bit a x) z

/-- Only arbitrarily close competitors need the frame count bound.
The actual frames may vary freely between competitors. -/
def BoundedFrames (m n : ℕ) (a : ℝ) (S : Set (Bool → Word)) (L : ℕ) : Prop :=
  ∀ r, Feasible m n a S r → ∀ s > r,
    ∃ w ∈ S, (∀ b, (frames m n (w b)).ncard ≤ L) ∧
      ∃ x z, MixedTracks m n s w (bit a x) z

/-- Bound all conjugates of each offset along close competitors. -/
def BoundedSize (m n : ℕ) (a : ℝ) (S : Set (Bool → Word)) (H : ℝ) : Prop :=
  ∀ r, Feasible m n a S r → ∀ s > r,
    ∃ w ∈ S, (∀ b, ∀ u : Word, u <:+ w b →
      CyclotomicSize (m.lcm n) H (point m n u 0)) ∧
      ∃ x z, MixedTracks m n s w (bit a x) z

private theorem expand_track (hN : m.lcm n ≠ 0)
    (h : MixedTracks m n r w (bit a x) z) :
    ∃ v : Bool → List Letter, Tracks (m.lcm n) r v (bit a x) z ∧
      ∀ b y, globalWord (m.lcm n) (v b) y = point m n (w b) y := by
  choose v he hv using fun b ↦ expand_mixed hN (w b)
  have valid (i) := (hv _ _ _).mpr (h.1 i)
  refine ⟨v, ⟨valid, fun i ↦ ?_, h.2.2⟩, he⟩
  rw [h.2.1, IntervalWalk.applyWord_eq_globalWord_of_valid (valid i), he]

private theorem translates (hN : m.lcm n ≠ 0) (ha : Irrational a) (hp : 0 < a)
    (ho : a < 1) (h : MixedTracks m n r w (bit a x) z) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b y, point m n (w b) y = y + (if b then a - 1 else a) • d := by
  obtain ⟨v, hv, he⟩ := expand_track hN h
  obtain ⟨_, d, hd, hw, _⟩ := (tracks_iff_selectedCost hN ha hp ho hv.pos.le v z).mp hv
  exact ⟨d, hd, fun b y ↦ (he b y).symm.trans (hw b y)⟩

private theorem least_pair (hN : m.lcm n ≠ 0) (ha : Irrational a) (hp : 0 < a)
    (ho : a < 1) (h : MixedTracks m n r w (bit a x) z) :
    ∃ R : ℝ, (∀ u s, R ≤ s ↔ ∃ y, MixedTracks m n s w (bit a u) y) ∧
      ∃ d : ℂ, d ≠ 0 ∧ (∀ b y, point m n (w b) y = y + (if b then a - 1 else a) • d) ∧
        ∃ c ∈ cyclotomicField (m.lcm n), IsAlgebraic ℚ R ∧
          (R : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) ∧
          ∀ u, MixedTracks m n R w (bit a u) (fun i ↦ c + site d a u i) := by
  obtain ⟨d, hd, hw⟩ := translates hN ha hp ho h
  obtain ⟨c, hc, R, hR, hs, H, hl⟩ := minimum_mixedTracks hN ha hp ho hd hw
  have pos {b : ℝ} {x : ℝ} {z : ℕ → ℂ} (h : MixedTracks m n b w (bit a x) z) : 0 ≤ b := by
    obtain ⟨_, hv, _⟩ := expand_track hN h
    exact hv.pos.le
  refine ⟨R, fun u s ↦ ⟨fun e ↦ (hl u s ((pos (H u)).trans e)).mp e, ?_⟩,
    d, hd, hw, c, hc, hR, hs, H⟩
  exact fun ⟨y, hy⟩ ↦ (hl u s (pos hy)).mpr ⟨y, hy⟩

private theorem root_power {j N : ℕ} (hN : N ≠ 0) (hj : j ∣ N) (k : ℤ) :
    (root j ^ k) ^ N = 1 := by
  have hr : IsPrimitiveRoot (root j) j := isPrimitiveRoot_factor (ne_zero_of_dvd_ne_zero hN hj)
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    (hr.pow_eq_one_iff_dvd _).mpr hj, one_zpow]

private abbrev Profile := (ℂ → ℂ) × (ℝ → ℂ → Prop)

private def profile (m n : ℕ) (u : Word) : Profile :=
  (point m n u, fun s ↦ Active m n s u)

/-- Signed exponents are unbounded even with a block cap. The map and
the full radius-dependent active domain have only finitely many values. -/
private theorem finite_profiles (hN : m.lcm n ≠ 0) (L : ℕ) :
    (profile m n '' {u : Word | u.length < L}).Finite := by
  let N := m.lcm n
  let : NeZero N := ⟨hN⟩
  let next (p : (Bool × Fin N) × Profile) : Profile :=
    let c := Physics.SpinMask.center p.1.1
    (fun z ↦ c + root N ^ (p.1.2 : ℕ) * (p.2.1 z - c),
      fun r z ↦ p.2.2 r z ∧ dist (p.2.1 z) c ≤ r)
  induction L with
  | zero => simp
  | succ L ih =>
    apply (((finite_univ (α := Bool × Fin N)).prod ih).image next |>.insert
      (profile m n [])).subset
    rintro _ ⟨u, hu, rfl⟩
    cases u with
    | nil => exact Or.inl rfl
    | cons p u =>
      obtain ⟨b, k⟩ := p
      have hr : IsPrimitiveRoot (root N) N := isPrimitiveRoot_factor hN
      obtain ⟨i, hi, he⟩ := hr.eq_pow_of_pow_eq_one (root_power hN (order_dvd m n b) k)
      refine Or.inr ⟨((b, ⟨i, hi⟩), profile m n u), ⟨mem_univ _, u, Nat.lt_of_succ_lt_succ hu,
        rfl⟩, ?_⟩
      apply Prod.ext
      · funext y
        simp only [next, profile, point, rot, he]
      · funext s y
        rfl

private def key (m n : ℕ) (w : Bool → Word) := fun b ↦ profile m n (w b)

private theorem of_key {v : Bool → Word} (he : key m n v = key m n w)
    (h : MixedTracks m n r w (bit a x) z) : MixedTracks m n r v (bit a x) z := by
  have hp (b) : profile m n (v b) = profile m n (w b) := congrFun he b
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, h.2.2⟩
  · change (profile m n (v (bit a x i))).2 r (z i)
    rw [hp]
    exact h.1 i
  · change z (i + 1) = (profile m n (v (bit a x i))).1 (z i)
    rw [hp]
    exact h.2.1 i

private theorem minimum_of_short (hN : m.lcm n ≠ 0) (ha : Irrational a) (hp : 0 < a)
    (ho : a < 1) (hne : ∃ r, Feasible m n a S r)
    (hL : ∀ r, Feasible m n a S r → ∀ s > r,
      ∃ w ∈ S, (∀ b, (w b).length < L ∧ Shortest m n (w b)) ∧
        ∃ x z, MixedTracks m n s w (bit a x) z) :
    Optimum m n a S L := by
  classical
  let U := {w ∈ S | (∀ b, (w b).length < L ∧ Shortest m n (w b)) ∧
    ∃ r x z, MixedTracks m n r w (bit a x) z}
  have hu : U.Nonempty := by
    obtain ⟨r, hr⟩ := hne
    obtain ⟨v, hv, hl, h⟩ := hL r hr (r + 1) (by linarith)
    exact ⟨v, hv, hl, _, h⟩
  have hf : (key m n '' U).Finite := by
    apply (Set.Finite.pi (fun _ : Bool ↦ finite_profiles hN L)).subset
    rintro _ ⟨v, hv, rfl⟩
    exact mem_pi.mpr fun b _ ↦ ⟨v b, (hv.2.1 b).1, rfl⟩
  have reps (q) (hq : q ∈ key m n '' U) : ∃ v ∈ U, key m n v = q := hq
  choose! rep hr he using reps
  choose! r x z h using fun v (hv : v ∈ U) ↦ hv.2.2
  choose! R hR cert using fun v (hv : v ∈ U) ↦ least_pair hN ha hp ho (h v hv)
  obtain ⟨_, ⟨q, hq, rfl⟩, hmin⟩ := exists_min_image (rep '' (key m n '' U)) R
    (hf.image _) ((hu.image _).image _)
  obtain ⟨d, hd, hw, c, hc, hA, hsq, htrack⟩ := cert _ (hr q hq)
  refine ⟨rep q, (hr q hq).1, (hr q hq).2.1, d, hd, hw, c, hc, _, hA, hsq, htrack,
    fun x r ↦ ⟨fun e ↦ ⟨_, (hr q hq).1, (hR _ (hr q hq) x r).mp e⟩, ?_⟩⟩
  rintro ⟨v, hv, z, hz⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  obtain ⟨u, hu, hl, y, t, ht⟩ := hL r ⟨v, hv, x, z, hz⟩ s hs
  have hk : key m n u ∈ key m n '' U := ⟨u, ⟨hu, hl, s, y, t, ht⟩, rfl⟩
  exact (hmin _ ⟨_, hk, rfl⟩).trans
    ((hR _ (hr _ hk) y s).mpr ⟨t, of_key (he _ hk) ht⟩)

private theorem minimum_with_factor (hm : m ≠ 0) (hn : n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hS : Stable m n S) (hne : ∃ r, Feasible m n a S r)
    (hF : BoundedFrames m n a S L) {k : ℕ}
    (bound : ∀ {u : Word} {d : ℂ}, Shortest m n u → d ≠ 0 →
      (∀ y, point m n u y = y + d) → u.length < (frames m n u).ncard * k) :
    Optimum m n a S (L * k) := by
  have hN := Nat.lcm_ne_zero hm hn
  apply minimum_of_short hN ha hp ho hne
  intro r hr s hs
  obtain ⟨w, hw, hf, x, z, hz⟩ := hF r hr s hs
  obtain ⟨d, hd, he⟩ := translates hN ha hp ho hz
  choose v hv _ hs using fun b ↦ exists_shortest m n (w b)
  refine ⟨v, hS w hw v hv, fun b ↦ ⟨?_, hs b⟩, x, z, fun i ↦ (hv _).active _ _ (hz.1 i),
    fun i ↦ ?_, hz.2.2⟩
  · have hne : (if b then a - 1 else a) • d ≠ 0 := by
      apply smul_ne_zero _ hd
      cases b
      · exact hp.ne'
      · exact sub_ne_zero.mpr ho.ne
    have hb := bound (hs b) hne (by rw [(hv b).map_eq]; exact he b)
    exact hb.trans_le (Nat.mul_le_mul_right k
      ((ncard_le_ncard (hv b).subset (finite_frames _ _ _)).trans (hf b)))
  · rw [(hv _).map_eq, hz.2.1]

/-- A uniform bound on the count of visited frames gives an attained
algebraic optimum. Neither the signed totals nor the frames themselves
need to range over finite sets. -/
theorem minimum_of_bounded_frames (hm : m ≠ 0) (hn : n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hS : Stable m n S) (hne : ∃ r, Feasible m n a S r)
    (hF : BoundedFrames m n a S L) : Optimum m n a S (L * m.gcd n) :=
  minimum_with_factor hm hn ha hp ho hS hne hF fun hs hd hw ↦ hs.length_lt hm hn hd hw

/-- Use the exact unrestricted multiplicity for orders above one. -/
theorem minimum_exact (hm : 1 < m) (hn : 1 < n) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hS : Stable m n S) (hne : ∃ r, Feasible m n a S r)
    (hF : BoundedFrames m n a S L) : Optimum m n a S (L * multiplicity m n) :=
  minimum_with_factor (by omega) (by omega) ha hp ho hS hne hF
    fun hs hd hw ↦ hs.length_lt_exact hm hn hd hw

/-- At a common prime order the bound loses no factor of the order. -/
theorem minimum_prime (hp : n.Prime) (ha : Irrational a) (h₀ : 0 < a) (h₁ : a < 1)
    (hS : Stable n n S) (hne : ∃ r, Feasible n n a S r) (hF : BoundedFrames n n a S L) :
    Optimum n n a S L := by
  simpa using minimum_with_factor hp.ne_zero hp.ne_zero ha h₀ h₁ hS hne hF (k := 1)
    (fun hs hd hw ↦ by simpa using hs.length_lt_prime hp hd hw)

/-- Bound on all conjugates of any signed affine offset. -/
theorem point_size (hN : m.lcm n ≠ 0) (u : Word) :
    CyclotomicSize (m.lcm n) (2 * u.length) (point m n u 0) := by
  induction u with
  | nil => simpa [point] using CyclotomicSize.zero (m.lcm n)
  | cons p u ih =>
    obtain ⟨b, k⟩ := p
    have hc : CyclotomicSize (m.lcm n) 1 (Physics.SpinMask.center b) := by
      cases b
      · exact (CyclotomicSize.one _).neg
      · exact CyclotomicSize.one _
    have hr := CyclotomicSize.of_pow_eq_one hN (root_power hN (order_dvd m n b) k)
    refine (hc.add (hr.mul (ih.sub hc))).mono ?_
    rw [List.length_cons, Nat.cast_succ]
    linarith

/-- Finite universe of affine frames with bounded conjugates of the offset.
The count is at most the number of offsets times the common order. -/
theorem finite_of_size (hN : 3 ≤ m.lcm n) (H : ℝ) :
    ∃ A : Set (ℂ → ℂ), A.Finite ∧
      A.ncard ≤ m.lcm n * {c | CyclotomicSize (m.lcm n) H c}.ncard ∧
      ∀ u : Word, point m n u ∈ A ↔ CyclotomicSize (m.lcm n) H (point m n u 0) := by
  let N := m.lcm n
  have hn : N ≠ 0 := by unfold N; omega
  let : NeZero N := ⟨hn⟩
  let T := (univ : Set (Fin N)) ×ˢ {c | CyclotomicSize N H c}
  have hf : T.Finite := finite_univ.prod (finite_cyclotomicSize hN H)
  let f (p : Fin N × ℂ) := fun z : ℂ ↦ root N ^ (p.1 : ℕ) * z + p.2
  refine ⟨f '' T, hf.image _, (ncard_image_le hf).trans ?_, fun u ↦ ⟨?_, ?_⟩⟩
  · simp [T, ncard_prod, N]
  · rintro ⟨⟨i, c⟩, ⟨_, hc⟩, he⟩
    rwa [← he, show f (i, c) 0 = c by simp [f]]
  · intro hc
    have hr : IsPrimitiveRoot (root N) N := isPrimitiveRoot_factor hn
    have he : (root m ^ turns u false * root n ^ turns u true) ^ N = 1 := by
      rw [mul_pow, root_power hn (Nat.dvd_lcm_left _ _), root_power hn (Nat.dvd_lcm_right _ _),
        one_mul]
    obtain ⟨i, hi, hi'⟩ := hr.eq_pow_of_pow_eq_one he
    refine ⟨(⟨i, hi⟩, _), ⟨mem_univ _, hc⟩, ?_⟩
    funext y
    simp only [f, hi']
    exact (sub_eq_iff_eq_add.mp (slope m n u y)).symm

/-- A conjugate bound provides a uniform frame count, with no common
spelling or radius required. -/
theorem BoundedSize.frames_bound {H : ℝ} (h : BoundedSize m n a S H)
    (hN : 3 ≤ m.lcm n) :
    BoundedFrames m n a S (m.lcm n * {c | CyclotomicSize (m.lcm n) H c}.ncard) := by
  obtain ⟨A, hf, hL, hA⟩ := finite_of_size hN H
  intro r hr s hs
  obtain ⟨w, hw, hB, ht⟩ := h r hr s hs
  refine ⟨w, hw, fun b ↦ (ncard_le_ncard ?_ hf).trans hL, ht⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hA u).mpr (hB b u hu)

/-- Explicit block cap from a bound on all conjugates of the offsets. -/
theorem minimum_of_bounded_size (hN : 3 ≤ m.lcm n) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hS : Stable m n S) (hne : ∃ r, Feasible m n a S r)
    {H : ℝ} (hb : BoundedSize m n a S H) :
    Optimum m n a S (m.lcm n * {c | CyclotomicSize (m.lcm n) H c}.ncard * m.gcd n) :=
  minimum_of_bounded_frames (by rintro rfl; simp at hN) (by rintro rfl; simp at hN)
    ha hp ho hS hne (hb.frames_bound hN)

theorem Optimum.least (h : Optimum m n a S L) :
    ∃ R, IsLeast {r | Feasible m n a S r} R := by
  obtain ⟨v, hv, _, _, _, _, _, _, R, _, _, H, hl⟩ := h
  refine ⟨R, ⟨v, hv, 0, _, H 0⟩, ?_⟩
  rintro r ⟨u, hu, x, z, hz⟩
  exact (hl x r).mpr ⟨u, hu, z, hz⟩

private theorem replay {s : ℝ} (h : MixedTracks m n r w (bit a x) z) (hrs : r ≤ s) :
    MixedTracks m n s w (bit a x) z := by
  have mono (u : Word) (p : ℂ) (hu : Active m n r u p) : Active m n s u p := by
    induction u with
    | nil => trivial
    | cons t u ih =>
      obtain ⟨b, k⟩ := t
      exact ⟨ih hu.1, hu.2.trans hrs⟩
  exact ⟨fun i ↦ mono _ _ (h.1 i), h.2⟩

/-- Attainment is equivalent to a single conjugate bound on arbitrarily
close witnesses. A missed infimum forces escape in these coordinates. -/
theorem attained_iff_bounded_size (hN : 3 ≤ m.lcm n) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hS : Stable m n S) (hne : ∃ r, Feasible m n a S r) :
    (∃ R, IsLeast {r | Feasible m n a S r} R) ↔ ∃ H, BoundedSize m n a S H := by
  constructor
  · rintro ⟨R, ⟨w, hw, x, z, hz⟩, hl⟩
    let K := max (w false).length (w true).length
    refine ⟨2 * K, fun r hr s hs ↦ ⟨w, hw, fun b u hu ↦ ?_, x, z,
      replay hz ((hl hr).trans hs.le)⟩⟩
    have hk : (w b).length ≤ K := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (point_size (by omega) _).mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hu.length_le.trans hk)) (by norm_num))
  · rintro ⟨H, hb⟩
    exact (minimum_of_bounded_size hN ha hp ho hS hne hb).least

/-- Prescribed global maps and prescribed literal sums, using only the
specified affine frames along both words. -/
def Prescribed (m n : ℕ) (f : Bool → ℂ → ℂ) (t : Bool → Bool → ℤ)
    (A : Set (ℂ → ℂ)) : Set (Bool → Word) :=
  {w | ∀ b, point m n (w b) = f b ∧ turns (w b) = t b ∧ frames m n (w b) ⊆ A}

theorem stable_prescribed (m n : ℕ) (f : Bool → ℂ → ℂ) (t : Bool → Bool → ℤ)
    (A : Set (ℂ → ℂ)) : Stable m n (Prescribed m n f t A) := by
  intro u hu v hv b
  exact ⟨(hv b).map_eq.trans (hu b).1, (hv b).sums.trans (hu b).2.1,
    (hv b).subset.trans (hu b).2.2⟩

/-- A fixed finite frame set suffices. Any pair in the family spelling
the mechanical translations gives the required feasibility. -/
theorem minimum_prescribed (hm : m ≠ 0) (hn : n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) {d : ℂ} (hd : d ≠ 0)
    {f : Bool → ℂ → ℂ} (hf : ∀ b y, f b y = y + (if b then a - 1 else a) • d)
    {t : Bool → Bool → ℤ} {A : Set (ℂ → ℂ)} (hA : A.Finite)
    (hne : (Prescribed m n f t A).Nonempty) :
    Optimum m n a (Prescribed m n f t A) (A.ncard * m.gcd n) := by
  obtain ⟨w, hw⟩ := hne
  have h (b y) : point m n (w b) y = y + (if b then a - 1 else a) • d := by
    rw [(hw b).1, hf]
  obtain ⟨_, _, R, _, _, H, _⟩ := minimum_mixedTracks (Nat.lcm_ne_zero hm hn) ha hp ho hd h
  apply minimum_of_bounded_frames hm hn ha hp ho (stable_prescribed _ _ _ _ _)
    ⟨R, w, hw, 0, _, H 0⟩
  rintro r ⟨v, hv, x, z, hz⟩ s hs
  exact ⟨v, hv, fun b ↦ ncard_le_ncard (hv b).2.2 hA, x, z, replay hz hs.le⟩

end TDCSG.CriticalRadius.Sturmian.SpellingReduction
