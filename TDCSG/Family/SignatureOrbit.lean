/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.Separation
public import TDCSG.Family.SpinLift
import Mathlib.Data.Set.Finite.Powerset
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Disk signatures on orbits

Within one signature class, a word following active rotations acts by the same affine map
at every point of the class. A class that meets a disk is bounded, so two returning words with
the same linear coefficient must agree. Consequently each signature occurs at only finitely
many points of any one orbit. The conjugate disks, and their associated sign permutations,
form infinite families exactly when the disk group is infinite.
-/

@[expose] public section

open Equiv Metric Polynomial Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

/-- Equal disk signatures stay equal under the two-disk group. -/
theorem diskTestSignature_apply_eq {n : ℕ} {r : ℝ} {g : Perm ℂ} (hg : g ∈ GG n n r r)
    {p q : ℂ} (h : diskTestSignature n r p = diskTestSignature n r q) :
    diskTestSignature n r (g p) = diskTestSignature n r (g q) := by
  ext t
  exact Set.ext_iff.1 h (t.1 * ⟨g, hg⟩, t.2)

private theorem reachableFrame_agrees_on_signature {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) :
    ∃ g ∈ GG n n r r, ∀ z, diskTestSignature n r z = diskTestSignature n r p →
      g z = f.1 * z + f.2 := by
  induction hf with
  | one => exact ⟨1, (GG n n r r).one_mem, by simp⟩
  | @step u b c hf hc hmem ih =>
    obtain ⟨g, hg, haction⟩ := ih
    refine ⟨diskPerm n c r * g, (GG n n r r).mul_mem (diskPerm_mem_GG_of_mem_centers hc) hg,
      fun z hz ↦ ?_⟩
    have ht : (⟨g, hg⟩, ⟨c, hc⟩) ∈ diskTestSignature n r p := by
      change g p ∈ closedBall c r
      rwa [haction p rfl]
    have htz : (⟨g, hg⟩, ⟨c, hc⟩) ∈ diskTestSignature n r z := hz.symm ▸ ht
    have hzmem : g z ∈ closedBall c r := htz
    rw [Perm.mul_apply, diskPerm_apply, diskRotation_of_mem hzmem]
    simp only [haction z hz, rotation, Letter.factor]
    ring

private theorem eq_zero_of_mapsTo_add {X : Set ℂ} {c p d : ℂ} {r : ℝ}
    (hp : p ∈ X) (hX : X ⊆ closedBall c r) (h : MapsTo (fun z ↦ z + d) X X) : d = 0 := by
  by_contra hd
  have hpos := norm_pos_iff.2 hd
  have hmem (j : ℕ) : p + (j : ℂ) * d ∈ X := by
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using h ih
  obtain ⟨j, hj⟩ := exists_nat_gt ((r + ‖p - c‖) / ‖d‖)
  have hjbound := mem_closedBall.1 (hX (hmem j))
  rw [dist_eq_norm] at hjbound
  have hle := norm_sub_le (p + (j : ℂ) * d - c) (p - c)
  rw [show p + (j : ℂ) * d - c - (p - c) = (j : ℂ) * d by ring,
    norm_mul, Complex.norm_natCast] at hle
  exact ((div_lt_iff₀ hpos).1 hj).not_ge (hle.trans (add_le_add_left hjbound _))

private theorem eq_of_same_fst_of_returns_to_signature {n : ℕ} {r : ℝ} {p c : ℂ}
    {f k : ℂ × ℂ} (hf : ReachableFrame n r p f) (hk : ReachableFrame n r p k)
    (hfp : diskTestSignature n r (f.1 * p + f.2) = diskTestSignature n r p)
    (hkp : diskTestSignature n r (k.1 * p + k.2) = diskTestSignature n r p)
    (hX : {z | diskTestSignature n r z = diskTestSignature n r p} ⊆ closedBall c r)
    (hfst : f.1 = k.1) : f = k := by
  let X := {z | diskTestSignature n r z = diskTestSignature n r p}
  obtain ⟨g, hg, hgf⟩ := reachableFrame_agrees_on_signature hf
  obtain ⟨a, ha, hak⟩ := reachableFrame_agrees_on_signature hk
  have hgp : diskTestSignature n r (g p) = diskTestSignature n r p := hgf p rfl ▸ hfp
  have hap : diskTestSignature n r (a p) = diskTestSignature n r p := hak p rfl ▸ hkp
  have hmaps : MapsTo g X X :=
    fun _ hz ↦ (diskTestSignature_apply_eq hg hz).trans hgp
  have hainv := (GG n n r r).inv_mem ha
  have hapinv := diskTestSignature_apply_eq hainv hap
  change diskTestSignature n r (a.symm (a p)) = diskTestSignature n r (a.symm p) at hapinv
  rw [a.symm_apply_apply] at hapinv
  have hinv : MapsTo a.symm X X :=
    fun _ hz ↦ (diskTestSignature_apply_eq hainv hz).trans hapinv.symm
  have htrans : MapsTo (fun z ↦ z + (f.2 - k.2)) X X := by
    intro z hz
    have hza := hinv hz
    have he : k.1 * a.symm z + k.2 = z := by rw [← hak (a.symm z) hza, a.apply_symm_apply]
    have ht : g (a.symm z) = z + (f.2 - k.2) := calc
      _ = f.1 * a.symm z + f.2 := hgf (a.symm z) hza
      _ = (k.1 * a.symm z + k.2) + (f.2 - k.2) := by rw [hfst]; ring
      _ = _ := by rw [he]
    change z + (f.2 - k.2) ∈ X
    rw [← ht]
    exact hmaps hza
  exact Prod.ext hfst (sub_eq_zero.1 (eq_zero_of_mapsTo_add (show p ∈ X from rfl) hX htrans))

/-- A disk signature is shared by only finitely many points of the same orbit. -/
theorem finite_orbit_inter_signature {n : ℕ} {r : ℝ} (p : ℂ) :
    (orbit n n r r p ∩ {z | diskTestSignature n r z = diskTestSignature n r p}).Finite := by
  by_cases hn : n = 0
  · subst n
    let _ : Finite (GG 0 0 r r) := by
      rw [GG_eq_bot_of_eq_one (diskPerm_zero _ _) (diskPerm_zero _ _)]
      infer_instance
    exact (finite_of_encard_le_coe (encard_orbit_le_card 0 0 r r p)).subset inter_subset_left
  by_cases hp : p ∈ diskUnion r r
  swap
  · have ho : orbit n n r r p ⊆ {p} := by
      rintro _ ⟨g, hg, rfl⟩
      exact apply_eq_of_notMem_ballUnion hg (by rwa [ballUnion_eq_diskUnion])
    exact (finite_singleton p).subset (inter_subset_left.trans ho)
  obtain ⟨c, hc, hpc⟩ : ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), p ∈ closedBall c r := by
    rcases hp with hl | hr
    · exact ⟨leftCenter, by simp, hl⟩
    · exact ⟨rightCenter, by simp, hr⟩
  let X := {z | diskTestSignature n r z = diskTestSignature n r p}
  have hX : X ⊆ closedBall c r := by
    intro z hz
    have ht : (⟨1, (GG n n r r).one_mem⟩, ⟨c, hc⟩) ∈ diskTestSignature n r p := hpc
    have ht' : (⟨1, (GG n n r r).one_mem⟩, ⟨c, hc⟩) ∈ diskTestSignature n r z :=
      (show diskTestSignature n r z = diskTestSignature n r p from hz).symm ▸ ht
    exact ht'
  let F := {f ∈ reachableFrames n r p | f.1 * p + f.2 ∈ X}
  have hinj : InjOn Prod.fst F :=
    fun _ hf _ hk h ↦ eq_of_same_fst_of_returns_to_signature hf.1 hk.1 hf.2 hk.2 hX h
  have hroots : Prod.fst '' F ⊆ (nthRootsFinset n (1 : ℂ) : Set ℂ) := by
    rintro _ ⟨f, hf, rfl⟩
    exact (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (hf.1.pow_fst_eq_one hn)
  have hfin : F.Finite :=
    ((nthRootsFinset n (1 : ℂ)).finite_toSet.subset hroots).of_finite_image hinj
  rw [← image_reachableFrames_eq_orbit hn]
  refine (hfin.image (fun f ↦ f.1 * p + f.2)).subset ?_
  rintro _ ⟨⟨f, hf, rfl⟩, hx⟩
  exact ⟨f, ⟨hf, hx⟩, rfl⟩

/-- The set of signatures on an orbit is infinite exactly when the orbit itself is infinite. -/
theorem infinite_diskTestSignature_image_iff {n : ℕ} {r : ℝ} (p : ℂ) :
    (diskTestSignature n r '' orbit n n r r p).Infinite ↔ (orbit n n r r p).Infinite := by
  change (¬ (diskTestSignature n r '' orbit n n r r p).Finite) ↔ ¬ (orbit n n r r p).Finite
  apply not_congr
  refine ⟨fun h ↦ h.of_finite_fibers (diskTestSignature n r) ?_, fun h ↦ h.image _⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [← orbit_eq_of_mem hq]
  exact finite_orbit_inter_signature q

/-- The disk pulled back to the base plane by a test permutation. -/
def diskTestSet {n : ℕ} {r : ℝ}
    (t : GG n n r r × ({leftCenter, rightCenter} : Set ℂ)) : Set ℂ :=
  {z | (t.1 : Perm ℂ) z ∈ closedBall (t.2 : ℂ) r}

/-- The set of distinct conjugate disks tested by the signature. -/
def conjugateDisks (n : ℕ) (r : ℝ) : Set (Set ℂ) :=
  range (diskTestSet (n := n) (r := r))

/-- There are infinitely many conjugate disks exactly when the two-disk group is infinite. -/
theorem infinite_conjugateDisks_iff (n : ℕ) (r : ℝ) :
    (conjugateDisks n r).Infinite ↔ Infinite (GG n n r r) := by
  refine ⟨fun h ↦ not_finite_iff_infinite.1 ?_, fun h hfin ↦ ?_⟩
  · intro hfin
    have : Finite ({leftCenter, rightCenter} : Set ℂ) :=
      ((finite_singleton rightCenter).insert leftCenter).to_subtype
    exact h (finite_range _)
  · obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 h
    apply (infinite_diskTestSignature_image_iff p).2 hp
    refine (hfin.powerset.image
      (fun A ↦ (diskTestSet (n := n) (r := r)) ⁻¹' A)).subset ?_
    rintro _ ⟨z, _, rfl⟩
    refine ⟨{D ∈ conjugateDisks n r | z ∈ D}, fun _ hD ↦ hD.1, ?_⟩
    ext t
    exact ⟨fun ht ↦ ht.2, fun ht ↦ ⟨mem_range_self t, ht⟩⟩

/-- The pure sign permutations associated to the conjugate disks. -/
noncomputable def conjugateSignPerms (n : ℕ) (r : ℝ) : Set (Perm ℂ × Perm SpinBundle) :=
  (fun S ↦ (1, signPerm S)) '' conjugateDisks n r

/-- At positive radius and nonzero order all conjugate sign permutations are lifted words. -/
theorem conjugateSignPerms_subset_spinLiftGroup {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) :
    conjugateSignPerms n r ⊆ spinLiftGroup n r := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact signPerm_preimage_mem_spinLiftGroup hn hr t.1.property t.2.property

/-- There are infinitely many distinct conjugate signs exactly when the disk group is infinite. -/
theorem infinite_conjugateSignPerms_iff (n : ℕ) (r : ℝ) :
    (conjugateSignPerms n r).Infinite ↔ Infinite (GG n n r r) := by
  have hi : Function.Injective (fun S ↦ ((1 : Perm ℂ), signPerm S)) :=
    fun _ _ h ↦ signPerm_injective (congrArg Prod.snd h)
  rw [conjugateSignPerms, infinite_image_iff hi.injOn, infinite_conjugateDisks_iff]

/-- If an order admits an infinite disk group, its conjugate signs form an infinite set
exactly at and above its critical radius. -/
theorem infinite_conjugateSignPerms_iff_criticalRadius_le {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (r : ℝ) : (conjugateSignPerms n r).Infinite ↔ criticalRadius n ≤ r := by
  rw [infinite_conjugateSignPerms_iff, ← mem_infiniteRadii, infiniteRadii_eq_Ici hn, mem_Ici]

/-- Above and at the attained critical radius there are infinitely many pure sign words. -/
theorem infinite_conjugateSignPerms_mem_spinLiftGroup {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    {r : ℝ} (hr : criticalRadius n ≤ r) :
    (conjugateSignPerms n r).Infinite ∧ conjugateSignPerms n r ⊆ spinLiftGroup n r :=
  ⟨(infinite_conjugateSignPerms_iff_criticalRadius_le hn r).2 hr,
    conjugateSignPerms_subset_spinLiftGroup (order_ne_zero_of_nonempty hn)
      (zero_lt_one.trans_le ((one_le_criticalRadius hn).trans hr))⟩

/-- Below the critical radius there are finitely many conjugate signs. -/
theorem finite_conjugateSignPerms_of_lt_criticalRadius {n : ℕ} {r : ℝ}
    (hr : r < criticalRadius n) : (conjugateSignPerms n r).Finite := by
  by_contra h
  exact not_finite_iff_infinite.2 ((infinite_conjugateSignPerms_iff n r).1 h)
    (finite_GG_of_lt_criticalRadius hr)

end TDCSG.Family

end
