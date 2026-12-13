/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetWalk
import TDCSG.CriticalRadius.CommonSourceShifts

/-!
# Equal-length bridges for a transverse tile

Paths through one finite vertex pool can be padded to a common length. Applying this
to the common source shifts gives switch segments taking the same number of ticks
for every shift, source, and tile position.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

namespace StripGraph.Path

variable {V : Type*} {E : Type} [NormedAddCommGroup E] {G : StripGraph V E}

/-- A finite path has a sequence of vertices that is constant from its terminal tick on. -/
private theorem exists_sequence {P : V → Prop} {u v : V} (hp : G.Path P u v) :
    ∃ m : ℕ, ∃ f : ℕ → V, f 0 = u ∧ (∀ i ≥ m, f i = v) ∧
      (∀ i, P (f i)) ∧ ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)) := by
  induction hp with
  | nil hu => exact ⟨0, fun _ ↦ _, rfl, fun _ _ ↦ rfl, fun _ ↦ hu, fun _ ↦ Or.inl rfl⟩
  | @cons u v w hu huv _ ih =>
    obtain ⟨m, f, hfirst, hlast, hactive, hstep⟩ := ih
    let g (i : ℕ) : V := Nat.casesOn i u f
    refine ⟨m + 1, g, rfl, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => exact hlast i (by omega)
    · intro i
      cases i with
      | zero => exact hu
      | succ i => exact hactive i
    · intro i
      cases i with
      | zero =>
        apply Or.inr
        change G.Adj u (f 0)
        rwa [hfirst]
      | succ i => exact hstep i

/-- Paths through a fixed finite pool can be padded to one positive length, even when the
active subset varies. Each sequence is extended by repeating its terminal vertex. -/
theorem exists_uniform_padded_length {C : Set V} (hC : C.Finite) :
    ∃ L : ℕ, 0 < L ∧ ∀ ⦃D : Set V⦄ ⦃u v : V⦄, D ⊆ C → G.Path (fun a ↦ a ∈ D) u v →
      ∃ f : ℕ → V, f 0 = u ∧ (∀ i ≥ L, f i = v) ∧ (∀ i, f i ∈ D) ∧
        ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)) := by
  classical
  let : Finite C := hC.to_subtype
  let active (U : Set C) (a : V) : Prop := ∃ ha : a ∈ C, (⟨a, ha⟩ : C) ∈ U
  let T := {t : Set C × C × C // G.Path (active t.1) t.2.1 t.2.2}
  let : Fintype T := Fintype.ofFinite T
  -- There are only finitely many reachable pairs of endpoints and active subsets.
  choose m f hf using fun t : T ↦ t.property.exists_sequence
  let L := max 1 (Finset.univ.sup m)
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro D u v hD hp
  let U : Set C := Subtype.val ⁻¹' D
  have hactive (a : V) : active U a ↔ a ∈ D :=
    ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hD ha, ha⟩⟩
  let t : T := ⟨(U, ⟨u, hD hp.source⟩, ⟨v, hD hp.target⟩),
    hp.mono fun a ↦ (hactive a).2⟩
  have hm : m t ≤ L := (Finset.le_sup (f := m) (Finset.mem_univ t)).trans (le_max_right ..)
  obtain ⟨hfirst, hlast, hverts, hstep⟩ := hf t
  exact ⟨f t, hfirst, fun i hi ↦ hlast i (hm.trans hi), fun i ↦ (hactive _).1 (hverts i), hstep⟩

end StripGraph.Path

open CosetWalk in
/-- An infinite bounded-transverse switch walk supplies three tile shifts with fixed-length
bridges in the plane. All bridges start and end at translates of a common finite set of
labelled sources, and all their centres lie in a translate of a fixed finite pool. -/
theorem exists_uniform_tile_bridges_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ DiskCenter) (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ (x v w d : ℂ) (F : Set ℂ) (S : Set (ℂ × ℂ)) (L : ℕ),
      F.Finite ∧ S.Nonempty ∧ S.Finite ∧ 0 < L ∧
      (∃ α β : ℝ, α ∈ Icc 0 1 ∧ β ∈ Icc 0 1 ∧ d = α • v + β • w) ∧
      (∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) ∧
      ∀ α ∈ Icc (0 : ℝ) 2, ∀ β ∈ Icc (0 : ℝ) 2, ∀ u ∈ S, ∀ g ∈ ({-v, -w, d} : Set ℂ),
        let z := α • v + β • w
        ∃ u' ∈ S, ∃ f : ℕ → ℂ × ℂ,
          f 0 = (z + u.1, u.2) ∧ f L = (z + g + u'.1, u'.2) ∧
          (∀ i, ∃ b ∈ F, (f i).1 = z + b) ∧
          (∀ i, (f i).2 ∈ DiskCenter) ∧ (∀ i, dist x (f i).1 ≤ r) ∧
          ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m *
            ((f (i + 1)).1 - (f i).1) = (f (i + 1)).2 - (f i).2 := by
  obtain ⟨G, x, S, C, v, w₀, d, hAdj, hS, hSfinite, hC, _, ⟨_, _, _, htile⟩, hpath⟩ :=
    exists_common_source_shifts_of_bounded_transverse_walk hn A H h w B hproper
      hinf hcoset hcenter hactive hstep
  obtain ⟨L, hL, hpadded⟩ := StripGraph.Path.exists_uniform_padded_length (G := G) hC
  let state (u : Vertex A H) : ℂ × ℂ := (center u, u.2.2)
  refine ⟨x, v, w₀, d, center '' C, state '' S, L, hC.image _, hS.image _, hSfinite.image _, hL,
    htile.exists_smul_add_smul, htile.nat_smul_ne, ?_⟩
  rintro α hα β hβ _ ⟨u, hu, rfl⟩ g hg
  let z := α • (v : ℂ) + β • (w₀ : ℂ)
  let D : Set (Vertex A H) := {i | i ∈ C ∧ dist (x - z) (center i) ≤ r}
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ ({-v, -w₀, d} : Set H), (t : ℂ) = g := by
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨-v, by simp, AddSubgroup.coe_neg H v⟩
    · exact ⟨-w₀, by simp, AddSubgroup.coe_neg H w₀⟩
    · exact ⟨d, by simp, rfl⟩
  obtain ⟨u', hu', f, hfirst, hlast, hpool, hswitch⟩ :
      ∃ u' ∈ S, ∃ f : ℕ → Vertex A H, f 0 = u ∧ f L = (u'.1, u'.2.1 + t, u'.2.2) ∧
        (∀ i, f i ∈ D) ∧ ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)) := by
    obtain ⟨u', hu', hp⟩ := hpath α hα β hβ u hu t ht
    by_cases ht₀ : t = 0
    · exact ⟨u, hu, fun _ ↦ u, rfl, by rw [ht₀, add_zero], fun _ ↦ hp.source,
        fun _ ↦ Or.inl rfl⟩
    · obtain ⟨f, hfirst, hlast, hpool, hswitch⟩ :=
        hpadded (D := D) (fun _ hi ↦ hi.1) hp
      exact ⟨u', hu', f, hfirst, hlast L le_rfl, hpool, hswitch⟩
  let f' (i : ℕ) : ℂ × ℂ := (z + center (f i), (f i).2.2)
  refine ⟨state u', mem_image_of_mem _ hu', f', ?_, ?_,
    fun i ↦ ⟨center (f i), mem_image_of_mem _ (hpool i).1, rfl⟩,
    fun i ↦ (f i).2.2.property, ?_, ?_⟩
  · dsimp only [f', state]
    rw [hfirst]
  · dsimp only [f', state, Prod.fst, Prod.snd]
    rw [hlast]
    congr 1
    simp only [CosetWalk.center, AddSubgroup.coe_add]
    change z + ((u'.1 : ℂ) + ((u'.2.1 : ℂ) + (t : ℂ))) =
      z + (t : ℂ) + ((u'.1 : ℂ) + (u'.2.1 : ℂ))
    abel
  · intro i
    simpa only [f', Prod.fst, dist_eq_norm, sub_add_eq_sub_sub] using (hpool i).2
  · intro i
    obtain heq | hadj := hswitch i
    · exact ⟨0, by dsimp only [f']; rw [heq, sub_self, sub_self, mul_zero]⟩
    · rw [hAdj] at hadj
      simpa only [Adj, f', Prod.fst, Prod.snd, add_sub_add_left_eq_sub] using hadj

end TDCSG.CriticalRadius
