# Referee report on the physics library and kernel checks

Authors Eric Vergo and OpenAI GPT-6.3 Astra

**Verdict.** Lean 4.36.0 accepted all 449 requested theorem records and their
dependencies in a fresh kernel. All 38 applications through the compiled
[public library](../../TDCSG.lean) passed without warnings.

## Coverage

I integrated the [physics umbrella](../../TDCSG/Physics.lean) and resolved linter
warnings in the proofs. These fixes include making the finite mode bounds explicit,
narrowing the scope of classical reasoning and removing an unused decision procedure
from the assumptions of `unpack_isometry`. I was independent of the original proofs.

I compared the filenames in [the physics directory](../../TDCSG/Physics) with the
public imports and the module names Lean actually loaded. All 37 were present.
Selecting by **defining module** retains declarations in namespaces such as
`TDCSG.PermutationWires`, `TDCSG.Five`, `TDCSG.Exterior` and `TDCSG.Seven`.
I also included every public theorem from the four changed critical radius modules.

| Defining modules | Named public theorems | Public theorem records |
| --- | ---: | ---: |
| `TDCSG.Physics.*` | 302 | 433 |
| `TDCSG.CriticalRadius.FoldedChordCopy` | 3 | 3 |
| `TDCSG.CriticalRadius.FrameChord` | 4 | 4 |
| `TDCSG.CriticalRadius.LocalCopy` | 5 | 5 |
| `TDCSG.CriticalRadius.SevenClosePair` | 4 | 4 |
| Total | 318 | 449 |

Every named source theorem matched a compiled record in its own module.
The extra records include generated equations and structure lemmas. The umbrella
itself adds no theorems.

## Kernel and project checks

I ran `#print axioms` for each requested name, matched the responses to the inventory
and exported the roots together with `leanexport` 3.1.0. I decoded the name indices
in the export and found **50,572 distinct theorem names**, including all 449 requested
names. Both the printed dependencies and the exported axiom records give exactly
`propext`, `Classical.choice` and `Quot.sound` in aggregate. The default kernel
accepted the export from an empty environment with exit status zero.

I found no added placeholders, `native_decide`, unsafe declarations or additional
axioms. The Lean changes passed `git diff --check`. The full `lake build TDCSG`
passed with eight existing warnings in `CriticalRadius/Eight.lean` and twelve in
`CriticalRadius/Twelve.lean`, all for unused tactics.

`lake test` reported 4,654 checks passed and zero failures. PILean checked 16
animations with zero engine errors and no pair of labels closer than three pixels.
The project driver tests the orbit engine and figures. The independent applications
below exercise the exported physics results.

The kernel replay checks the formal statements and their dependencies. I used
Lean's own kernel and did not check unused private declarations or independently
implement the kernel. Physical interpretations depend on the definitions used
for the states, cuts, lifts and observations.

## Applications

1. The order-seven upper bound implies unbounded Rényi-2 entropy for some orbit at
   radius $1.623576155885$. The boundary test separately gives a returning word
   localizing a seed to within $1/1000$ at the actual critical radius. Neither test
   identifies the critical radius with the upper bound.
2. At order two the opposite disk gives two bits and the rotating disk gives zero.
   The exterior tests include infinitely many actions at radius zero and a fivefold
   branch where a new wall centre leaves the accepted set unchanged at equality.
3. At scale seven a 15-site burst crossing the cyclic seam is correctable. A
   16-site burst starting in block zero leaks information and has a mismatch
   fraction of $2/21$ under the specified alignment. At the
   widest tested extension the 22-site mismatch fraction is $2/3$. These examples do not imply
   that every erasure of 16 sites leaks information.
4. There is one reading at prime five, none at seven and four at eleven. I obtained
   a Bell state with entropy $\log_2 11$ and checked irrationality of the ratio of
   the logarithms of five and eleven.
5. The tests distinguish the two Fibonacci seam values at index $-1$ and equate
   them at index $1$. Erasing the first three one-sided readings still distinguishes
   phases zero and one half. Other applications check the two-disk probe map,
   a coincident pair of endpoints, a three-letter probe bank and its spin lift.
6. I checked the thirteenth lifted return at orders five and ten, excluded a
   unitary matrix at phase $i$ and centre one, and tested spectral membership
   at one and zero. I also checked the lattice bounds in orders seven, eight
   and twelve and nonzero equal-length rhomb sides at scale 17.

<details>
<summary>All 38 applications through the top-level import</summary>

Save this block as `.lake/PhysicsExamples.lean` and run
`lake env lean .lake/PhysicsExamples.lean`.

```lean
import TDCSG

open TDCSG TDCSG.CriticalRadius TDCSG.PermutationWires TDCSG.Physics

example : ∃ p, ∀ M : ℕ, ∃ m, (M : ℝ) <
    renyiTwo (orbitCutTensor 7 1.623576155885 (orbitWordBall 7 1.623576155885 m p)) :=
  (criticalRadius_le_iff_unbounded_renyiTwo (infiniteRadii_nonempty_iff.mpr (by decide)) _).mp
    Seven.criticalRadius_le_shiftedPair

example : criticalRadius 7 < 1.62357616 :=
  Seven.criticalRadius_le_shiftedPair.trans_lt (by norm_num)

example : transportedEntropy (permA 2 1) 1 {0, -2} (rightDisk 1) = 2 :=
  opposite_disk_two_bits.2

example : transportedEntropy (diskPerm 2 (-1) 1) 1 {0, -2} (Metric.closedBall (-1) 1) = 0 :=
  diskPerm_entropy_zero ..

example : (Set.range (Exterior.run 5 0)).Infinite :=
  Exterior.infinite_actions (by decide) _

example (x : ℂ) : Exterior.Active 5 (Real.sqrt (3 + Real.goldenRatio)) Five.Hidden.fullWord x ↔
    Exterior.Active 5 (Real.sqrt (3 + Real.goldenRatio)) Five.Hidden.prefixWord x :=
  Five.Hidden.no_new_cut le_rfl x

example : Exterior.pull 5 Five.Hidden.middleWord Letter.a ∉
    Exterior.walls 5 Five.Hidden.middleWord := Five.Hidden.new_centres.2

example : ‖Five.Rhomb.side 17 3‖ = ‖Five.Rhomb.side 17 9‖ := by
  rw [Five.Rhomb.norm_side, Five.Rhomb.norm_side]

example : 0 < ‖Five.Rhomb.side 17 3‖ := norm_pos_iff.mpr (Five.Rhomb.side_ne_zero 17 3)

open TDCSG.Physics.Code.Scale

example : (table (arc 11 (6 : Fin 7))).Correctable := (arc_burst 11 (6 : Fin 7)).correctable

example : (arc 11 (6 : Fin 7)).card = 15 := arc_card ..

example : (longer 7).card = 16 := longer_card 7

example : probability 7 false ≠ probability 7 true := by
  obtain ⟨h, ht⟩ := longer_leaks 7
  intro he
  rw [he, ht, mul_zero] at h
  exact zero_ne_one h

example : (table (longer 7)).loss (alignWide 0 (lastOffset 7)) = 2 / 21 := by
  rw [← wide_one, wide_loss _ _ (by decide)]
  norm_num

example : (wide 11 (6 : Fin 7) 7).card = 22 := wide_card _ _ (by decide)

example : (table (wide 11 (6 : Fin 7) 7)).loss (alignWide 11 6) = 2 / 3 := by
  rw [wide_loss _ _ (by decide)]
  norm_num

open TDCSG.Five.PrimeModes

example : Nat.card (Reading 5) = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [card_reading]
  decide

example : Nat.card (Reading 11) = 4 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [card_reading]
  decide

example : ¬Nonempty (Reading 7) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [nonempty_reading]
  decide

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example : ∃ f : Reading 11, renyiTwo (bell f) * Real.log 2 = Real.log 11 := by
  obtain ⟨f⟩ := (nonempty_reading (p := 11)).mpr (by decide)
  exact ⟨f, by simpa using entropy_bell f⟩

example : Irrational (Real.log 5 / Real.log 11) := by
  simpa using Spectral.log_ratio_irrational (p := 5) (q := 11) (by decide) (by decide) (by decide)

example : (1 : ℂ) ∈ spectrum ℂ Spectral.spin := by rw [Spectral.spin_spectrum]; simp

example : (0 : ℂ) ∉ spectrum ℂ Spectral.spin := by rw [Spectral.spin_spectrum]; simp

example : Fibonacci.lower 0 (-1) ≠ Fibonacci.upper (-1) := (Fibonacci.seam _).mpr (by decide)

example : Fibonacci.lower 0 1 = Fibonacci.upper 1 :=
  by_contra fun h => (by decide : ¬((1 : ℤ) = -1 ∨ (1 : ℤ) = 0)) ((Fibonacci.seam _).mp h)

example : ¬ Set.EqOn (Fibonacci.record 0) (Fibonacci.record (1/2)) ({0, 1, 2} : Set ℕ)ᶜ := by
  intro h
  have := Fibonacci.record_recover (by simp) (by constructor <;> norm_num)
    (by constructor <;> norm_num) h
  norm_num at this

example : Function.Injective (Holography.pair 5 2 ∘ Holography.probes 2) :=
  (Holography.subspace_recovery 5 (by norm_num : (1 : ℝ) < 2)).1

example : TDCSG.Tensor.cutValue (fun _ : Bool ↦ 0)
    (Holography.placed (Holography.endpointRecords 5 2)) = 0 := by
  rw [Holography.cutValue_endpoints _ (by norm_num), dist_self]

example : ∃ p w, WordValid 7 (criticalRadius 7) w p p ∧
    ∀ q, WordValid 7 (criticalRadius 7) w q q → dist q p < 1 / 1000 := by
  obtain ⟨p, _, _, h⟩ := exists_boundary_seed_returning_words_seven
  obtain ⟨w, _, hw, hb⟩ := h (1 / 1000) (by norm_num)
  exact ⟨p, w, hw, hb⟩

example : ∃ T : Finset (Holography.Probe 7 2), ∀ q,
    (Holography.bank T q = fun _ ↦ true) ↔ WordValid 7 2 [.a, .b, .a] q q := by
  obtain ⟨T, _, _, _, he, _⟩ := Holography.bank_frontier 7 (by norm_num : (0 : ℝ) < 2)
    [.a, .b, .a]
  exact ⟨T, he⟩

example (t : Holography.Probe 7 2) :
    (1, Family.signPerm {z | Holography.reading t z = true}) ∈ Family.spinLiftGroup 7 2 :=
  Holography.reading_lift (by decide) (by norm_num) t

example : Family.spinPhaseMatrix 1 Complex.I ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply spinPhaseMatrix_not_unitary one_ne_zero Complex.norm_I
  intro h
  have := congrArg Complex.im h
  norm_num at this

example : ∃ W, Exterior.Programs 7 (fun _ ↦ -1) W := by
  apply Exterior.program (by decide) rfl
  intro k
  exact ⟨0, 0, by simp⟩

open TDCSG.Lattice
example {ω : ℂ} (h : IsPrimitiveRoot ω 7) :
    {a : Fin 6 → ℤ | ‖mode ω a 1‖ ≤ 2 ∧ ‖mode ω a 2‖ ≤ 3 ∧ ‖mode ω a 3‖ ≤ 3}.Finite :=
  finite_seven h _ _

example {ω : ℂ} (h : IsPrimitiveRoot ω 8) :
    {a : Fin 4 → ℤ | ‖mode ω a 1‖ ≤ 2 ∧ ‖mode ω a 3‖ ≤ 3}.Finite :=
  finite_eight_twelve h (by decide) _ _

example {ω : ℂ} (h : IsPrimitiveRoot ω 12) :
    {a : Fin 4 → ℤ | ‖mode ω a 1‖ ≤ 2 ∧ ‖mode ω a 5‖ ≤ 3}.Finite :=
  finite_eight_twelve h (by decide) _ _

open TDCSG.Suspension

example :
    liftedWord 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase 0) 13)
      (fiveChord.point (fiveChord.phase 0)) =
    fiveSign (⌊13 * alpha⌋, 13) • Family.affineFrame (fiveChord.period (⌊13 * alpha⌋, 13)) := by
  simpa using five_lifted_path (x := 0) (by simp) 13

example :
    liftedWord 10 (criticalRadius 10) (tenChord.path (tenChord.phase 0) 13)
      (tenChord.point (tenChord.phase 0)) =
    Family.affineFrame (tenChord.period (⌊13 * beta⌋, 13)) := by
  simpa using ten_lifted_path (x := 0) (by simp) 13
```

</details>

## Reproducing the replay

From the repository root with dependencies installed, run `lake build TDCSG`
and `lake test`. Save the following as `.lake/PhysicsRoots.lean`.

```lean
import TDCSG
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let earlier := [`TDCSG.CriticalRadius.FoldedChordCopy, `TDCSG.CriticalRadius.FrameChord,
    `TDCSG.CriticalRadius.LocalCopy, `TDCSG.CriticalRadius.SevenClosePair]
  let selected (m : Name) := (`TDCSG.Physics).isPrefixOf m || earlier.contains m
  for m in env.header.moduleNames do
    if selected m then IO.println s!"MODULE {m}"
  for (n, ci) in env.constants do
    let .thmInfo _ := ci | continue
    unless isPrivateName n || n.isInternal do
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      if selected m then IO.println s!"ROOT {m} {n}"
```

Run this Bash block to check the printed axioms and decode the theorem records
in Lean export format 3.1.0. The final assertions pin the counts for this library.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=3
d=$(mktemp -d .lake/replay.XXXXXXXX)
lake env lean .lake/PhysicsRoots.lean > "$d/roots.log"
awk '/^ROOT / { print $3 }' "$d/roots.log" | LC_ALL=C sort -u > "$d/names"
( echo 'import TDCSG'; sed 's/^/#print axioms /' "$d/names" ) > "$d/Axioms.lean"
lake env lean "$d/Axioms.lean" > "$d/axioms.log"
lake env leanexport TDCSG -- $(cat "$d/names") > "$d/roots.ndjson"
lake env leanchecker --from-export "$d/roots.ndjson"
python3 - "$d" <<'PY'
import json, re, sys
from pathlib import Path

d = Path(sys.argv[1])
names = set((d / "names").read_text().splitlines())
out = (d / "axioms.log").read_text()
printed = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", out, re.M)
assert names == {n for n, _ in printed} and len(printed) == len(names)
axlist = {a.strip() for _, s in printed for a in s.split(",") if a}
assert axlist == {"propext", "Classical.choice", "Quot.sound"}
roots = names
names, theorems, axioms = {0: ""}, set(), set()
with (d / "roots.ndjson").open("rb") as records:
    for line in records:
        if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
            continue
        entry = json.loads(line)
        if "in" in entry:
            item = entry.get("str") or entry["num"]
            prefix = names[item["pre"]]
            suffix = str(item.get("str", item.get("i")))
            names[entry["in"]] = prefix + "." + suffix if prefix else suffix
        elif "thm" in entry:
            theorems.add(names[entry["thm"]["name"]])
        else:
            axioms.add(names[entry["axiom"]["name"]])
assert len(roots) == 449 and roots <= theorems, roots - theorems
assert axioms == {"propext", "Classical.choice", "Quot.sound"}
assert len(theorems) == 50572
print(len(roots), len(theorems), sorted(axioms))
PY
```
