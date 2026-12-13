# Referee report on exterior wall orbits and regularity

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The orbit, discontinuity and regularity statements agree with
their proofs under the stated hypotheses. All ten modules are available
through `import TDCSG`. Lean 4.36.0 accepted all 139 public theorem records
from both wall batches and their dependencies in a fresh kernel.

## Statements and scope

- Escape works from any mobile point at order at least two, with one
  translation word active on every forward repeat. At order greater than two,
  the transverse shift works in both endpoint frames. The active realization
  theorem keeps the entire affine map, including its slope, provided both
  endpoints are mobile. At order two and every positive radius, the fixed
  right boundary can separate two mobile points related by an unrestricted
  half-turn. A point in both closed disks has a singleton physical orbit at
  every order. [Escape proof](walls-escape.md) · [Orbit proof](walls-orbit.md)
- The density dichotomy concerns mobile sources at order greater than two
  and holds at every real radius. The auxiliary supercritical radius belongs
  to the interior argument for unrestricted density. It imposes no lower
  bound on the exterior radius. At orders three, four and six the exterior
  orbit is closed and has finite intersection with each bounded disk. At
  order five the five phase classes can coincide. [Orbit proof](walls-orbit.md)
- At positive radius and order greater than two, the discontinuity locus is
  the union of unrestricted test circles clipped to the complement of the
  open lens. At a mobile point a word with an active prefix isolates each
  specified circle locally, including where several circles meet. At a
  fixed boundary point the empty prefix suffices for the initial circle,
  and an active prefix cannot realize another centre. At crystallographic
  orders the family of unrestricted circles is locally finite and the
  clipped locus is closed. At radius zero the physical and unrestricted
  actions agree everywhere because each turn also fixes its own centre.
  The zero-radius locus is empty. [Locus proof](walls-locus.md)
- The positive-radius locus is meagre and null for additive Haar measure
  at every order greater than two. At noncrystallographic orders the regular
  and singular mobile sets both have closure equal to the closure of the
  mobile set. Two open disks of the original radius localize an arbitrary
  point, with their closed intersection also inside the desired
  neighbourhood. Their traces on the regular mobile set are clopen and form
  a basis. Zero-dimensionality and total disconnectedness apply to that
  subspace. [Regularity proof](walls-regular.md)

## Verification

The [wall umbrella](../../TDCSG/Walls.lean) exposes all 21 reviewed modules.
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG` passed. The build
emitted eight existing unused-tactic warnings in `CriticalRadius/Eight.lean`
and twelve in `CriticalRadius/Twelve.lean`. The wall modules emitted no
warnings and required only the import changes. I found no proof
placeholders, native decision calls, unsafe declarations or additional
axioms in the reviewed sources.

I selected public theorem records by defining module. This keeps theorems
in namespaces such as `TDCSG.Exterior`, as well as generated public
equations and structure lemmas.

| Batch | Modules | Named public theorems | Public theorem records |
| --- | ---: | ---: | ---: |
| Branch, growth, record and detour | 11 | 73 | 96 |
| Escape, orbit, locus and regularity | 10 | 40 | 43 |
| Total | 21 | 113 | 139 |

Every named theorem matched a record in its defining module.
`#print axioms` produced one result per record. The export from
`leanexport` 3.1.0 contained all 139 roots among 33,064 distinct theorem
names. The printed dependencies and the decoded export both give exactly
`propext`, `Classical.choice` and `Quot.sound` in aggregate.
`leanchecker --from-export` exited successfully after replay from the empty
environment.

The replay uses Lean's own kernel and covers the exported roots and their
dependency closure. It leaves unused private declarations outside that
closure. The earlier [wall review](referee-report-walls-first.md) records
the local orbit engine and animation checks. This review used 18 fresh
public-import applications to check the cases below.

<details>
<summary>Applications through the top-level import</summary>

Save the following as `.lake/WallsOrbitExamples.lean` and run
`lake env lean .lake/WallsOrbitExamples.lean`.

```lean
import TDCSG

open Set Metric TDCSG TDCSG.Exterior TDCSG.Supercritical

-- Tangency at the shared boundary freezes the physical orbit at r = 1.
example : TDCSG.Exterior.orbit 5 1 0 = {0} :=
  orbit_of_not_mobile (by simp [Mobile, dist_eq_norm]) ..

-- The shared boundary is still a discontinuity of some word.
example : (0 : ℂ) ∈ Locus 5 1 := by
  apply (mem_locus_iff (by decide) (by norm_num)).mpr
  refine ⟨.inl (by simp [dist_eq_norm]), -1, ⟨[], .a, rfl⟩, ?_⟩
  simp [dist_eq_norm]

-- A strict interior lens point has no jumps.
example : (0 : ℂ) ∉ Locus 5 2 := by
  intro h
  have h' := ((mem_locus_iff (by decide) (by norm_num)).mp h).1
  norm_num [dist_eq_norm] at h'

-- A boundary contact at radius one can realize a left test from a mobile source.
example : ∃ w l, pull 5 w l = -1 ∧ Active 5 1 w (-2) ∧
    ∀ᶠ z in nhds (-2 : ℂ), (¬ ContinuousAt (run 5 1 (w ++ [l])) z) ↔ dist z (-1) = 1 := by
  have hc : (-1 : ℂ) ∈ centers 5 := ⟨[], .a, rfl⟩
  apply exists_local_cut (by decide) (by norm_num) (.inr ?_) hc
  · rw [dist_eq_norm]; norm_num
  · rw [dist_eq_norm]; norm_num

-- Order two has forever-active escape but can fail endpoint classification.
example : ∃ d : ℂ, d ≠ 0 ∧ ∃ w, (∀ z, globalWord 2 w z = z + d) ∧
    ∀ k : ℕ, Active 2 1 w (1 + Complex.I + (k : ℂ) * d) := by
  have hm : Mobile 1 (1 + Complex.I) := by
    simpa only [Complex.ofReal_one, one_mul] using
      (halfTurn_counterexample (r := 1) (by norm_num)).1
  exact exists_escape (by decide) hm

example : 1 - Complex.I ∉ TDCSG.Exterior.orbit 2 1 (1 + Complex.I) :=
  by
    simpa only [TDCSG.Exterior.orbit, Set.mem_ofPred_eq, Set.mem_range, Complex.ofReal_one, one_mul] using
      (halfTurn_counterexample (r := 1) (by norm_num)).2.2.2

-- Active realization retains the original global motion at a negative radius.
example : ∃ w, Active 3 (-1) w 0 ∧ globalWord 3 w = globalWord 3 [.a, .b] := by
  apply active_word_of_mobile (by decide) <;> exact .inl (lt_of_lt_of_le (by norm_num) dist_nonneg)

-- All five phases coincide at their common centre whenever it is mobile.
example : (-1 : ℂ) ∈ TDCSG.Exterior.orbit 5 0 (-1) := by
  have hm : Mobile 0 (-1) := .inr (by norm_num [dist_eq_norm])
  exact (mem_orbit_five_iff hm).mpr ⟨hm, 4, 0, by simp, by ring⟩

private theorem notAdmissibleSix : ¬ Admissible 6 6 := by
  intro h
  exact h.2.2 (by decide)

private theorem admissibleFive : Admissible 5 5 := ⟨by decide, by decide, by decide⟩

example : IsClosed (Locus 6 1) := isClosed_locus (by decide) notAdmissibleSix (by norm_num)

example : (TDCSG.Exterior.orbit 6 8 0 ∩ closedBall 0 (-1)).Finite :=
  finite_orbit_inter_closedBall (by decide) notAdmissibleSix ..

example : closure (TDCSG.Exterior.orbit 6 0 0) ≠ closure {y | Mobile 0 y} :=
  fun h ↦ notAdmissibleSix ((closure_orbit_iff (by decide) (.inr (by simp [dist_eq_norm]))).mp h)

example : closure (TDCSG.Exterior.orbit 5 0 0) = univ := by
  have hm (z : ℂ) : Mobile 0 z := by
    by_cases h : z = -1
    · subst z; exact .inr (by norm_num [dist_eq_norm])
    · exact .inl (dist_pos.mpr h)
  have he : {y | Mobile 0 y} = univ := eq_univ_of_forall hm
  rw [closure_orbit admissibleFive (hm 0), he, closure_univ]

example : MeasureTheory.volume (Locus 3 1) = 0 := volume_locus (by decide) (by norm_num)

example : closure (Locus 5 1 ∩ {y | Mobile 1 y}) = closure (regular 5 1) := by
  rw [closure_locus_inter_mobile admissibleFive (by norm_num), closure_regular (by decide) (by norm_num)]

-- The localization estimate applies even to a point in the strict lens.
example : ∃ a ∈ centers 5, ∃ b ∈ centers 5, (0 : ℂ) ∈ ball a 2 ∩ ball b 2 ∧
    closedBall a 2 ∩ closedBall b 2 ⊆ ball 0 (1 / 1000) :=
  exists_two_disks admissibleFive (by norm_num) 0 (by norm_num)

example : TopologicalSpace.IsTopologicalBasis (diskPairs 5 1) :=
  isTopologicalBasis_diskPairs admissibleFive (by norm_num)

example : TotallyDisconnectedSpace (regular 5 1) :=
  totallyDisconnectedSpace_regular admissibleFive (by norm_num)

-- At zero radius the centre is fixed by the unrestricted turn too.
example (n : ℕ) : Locus n 0 = ∅ := by
  have hstep (l : Letter) (z : ℂ) : step n 0 l z = l.glob n z := by
    by_cases hz : z = l.center
    · subst z
      simp [step, Letter.glob]
    · simp [step, dist_pos.mpr hz]
  have hrun (w : List Letter) (z : ℂ) : run n 0 w z = globalWord n w z := by
    induction w generalizing z with
    | nil => rfl
    | cons l w ih => rw [run, globalWord, hstep, ih]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨w, hw⟩
  apply hw
  have he : run n 0 w = globalWord n w := funext (hrun w)
  rw [he]
  exact (isometry_global n w).continuous.continuousAt
```

</details>

## Reproducing the replay

Build `TDCSG` and save the following as `.lake/WallsRoots.lean`.

```lean
import TDCSG
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let selected (m : Name) := (`TDCSG.Walls).isPrefixOf m && m != `TDCSG.Walls
  for m in env.header.moduleNames do
    if selected m then IO.println s!"MODULE {m}"
  for (n, ci) in env.constants do
    let .thmInfo _ := ci | continue
    unless isPrivateName n || n.isInternal do
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      if selected m then IO.println s!"ROOT {m} {n}"
```

The inventory below applies to the 21 modules in this report. For a later
revision that adds wall modules, restrict the selector to the modules in
these two batches to reproduce the same coverage.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=3
d=$(mktemp -d .lake/walls-replay.XXXXXXXX)
lake env lean .lake/WallsRoots.lean > "$d/roots.log"
awk '/^ROOT / { print $3 }' "$d/roots.log" | LC_ALL=C sort -u > "$d/names"
( echo 'import TDCSG'; sed 's/^/#print axioms /' "$d/names" ) > "$d/Axioms.lean"
lake env lean "$d/Axioms.lean" > "$d/axioms.log"
lake env leanexport TDCSG -- $(cat "$d/names") > "$d/roots.ndjson"
lake env leanchecker --from-export "$d/roots.ndjson"
```

The [physics kernel report](referee-report-physics-kernel.md) gives the Python
decoder for the same export format. Use counts of 139 roots and 33,064
distinct theorem names for this export.
