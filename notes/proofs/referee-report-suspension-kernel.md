# Referee report on the suspension library and kernel checks

Authors Eric Vergo and OpenAI GPT-6.3 Astra

**Verdict.** Lean 4.36.0 accepted all 332 requested public theorem records and their
transitive dependencies. All 53 independent applications through the compiled
[public library](../../TDCSG.lean) passed.

## Scope

I integrated the [suspension umbrella](../../TDCSG/Suspension.lean) and made local
style fixes in `AnalyticTorus`, `ItineraryValidity` and `LetterFlow`. I was independent
of the original proof authors. I compared the 35 source filenames under
[`TDCSG/Suspension`](../../TDCSG/Suspension) with the public imports and the modules
loaded by Lean. Every source was present. I selected public theorem records by defining
module, which preserves nested namespaces such as `Origami` and covers the earlier
helpers even when their names begin with `TDCSG.Seven`.

| Defining modules | Named public theorems in source | Public theorem records |
| --- | ---: | ---: |
| `TDCSG.Suspension.*` | 228 | 314 |
| `TDCSG.CriticalRadius.ChordCopy` | 4 | 4 |
| `TDCSG.CriticalRadius.Nonempty` | 8 | 8 |
| `TDCSG.CriticalRadius.SevenChordCopy` | 6 | 6 |
| Total | 246 | 332 |

I matched the theorem names in the source, including those with attributes, against
the compiled records. The larger count includes generated lemmas such as equations
and structure projections. In the three earlier modules I included every public theorem.
The replay covers `exists_list_simulators`, `translations_twentyNine_of_seven_le`,
`exists_infinite_chordReach_twentyNine_of_seven_le` and
`exists_algebraic_scaled_right_of_closePair`.

## Kernel replay

I ran `#print axioms` on each selected theorem and checked the output against the
requested names. I then exported all roots together from `TDCSG` with `leanexport`
3.1.0. Decoding the name indices in the exported JSON lines gave **45,911 distinct
theorem names**, including every requested root. The printed dependencies and the
exported axiom records both gave exactly `propext`, `Classical.choice` and `Quot.sound`
in aggregate. The default Lean kernel accepted the entire export from an empty
environment with exit status zero.

I found no added proof placeholders, `native_decide`, unsafe code or new axiom
declarations. The Lean changes passed `git diff --check`. The final `lake build TDCSG`
completed successfully. Its only warnings were 20 existing unused tactic warnings
in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.

## Applications through the top-level import

I tested the following consequences in a fresh Lean file beginning with `import TDCSG`.

1. **Tori and clocks.** The fibre over zero has five points. Translating by a deck
   transformation preserves the projected unit-speed flow, and a nonidentity deck
   transformation takes a marked point outside the marked set. I tested density of
   the order-ten flow, the change of time for the letter flows and the failure of a
   same-time identity. At phase zero, the length of the fivefold word gives the first
   positive return to the letter section. Starting both clocks at zero, the fivefold
   path uses at least eight extra letters over ten steps.
2. **First returns and boundaries.** For the induction from $\beta$ to $-\alpha$,
   the initial point zero returns in four steps. The point $\beta\alpha$ returns
   in three steps to zero, checking the switch convention at equality. At the
   fivefold switch the first word has two consecutive contact tests. For the tenfold
   path I checked three contacts at the left endpoint and the strict cost at phase
   $1/5$. The phases $1/5$ and $4/5$ project to the same point but their global words
   send zero to different points. The prescribed projection cannot intertwine both
   generators of the tenfold and fivefold disk actions.
3. **Periods.** I checked injectivity of the fivefold period map, density of the
   tenfold transverse coordinates and a thirteen-step global translation formula.
   The two real-linear developments fail complex differentiability on the whole
   plane. An entire function with both tenfold return periods takes equal values
   at zero and one.
4. **Square gluings.** I applied the sheet transfer from sheet one to sheet four
   and tested eleven steps of the staircase. The gluing `dihedral 13` has one vertex,
   54 edges and Euler characteristic $-26$. I checked existence at equality for
   orders five, eight, ten and twelve, and failure below the fivefold threshold for
   the L shape. An empty gluing satisfies the realization predicate even at radius
   $-1$, which explains why the converse needs positive degree. I also specialized
   the common finite word sets to one square at order eight and 27 squares at order
   twelve, retaining the choice of word before the quantifier over larger radii.
5. **Selected and strict words.** At orders eight and twelve I obtained a legal word
   rotating phase zero at the exact critical radius. I also excluded a strict
   two-word chart there at each prescribed speed and verified existence at order
   eight after increasing the radius by $1/100$. A strict chart requires both words
   to have slack on the whole closed ball. The selected words can depend on the
   starting point, and their disk tests permit equality.
6. **Order seven.** I obtained one word taking zero to the same nonzero point for
   every radius at least $1.623576492$. I then recovered the upper bound on the
   critical radius from a nonempty square gluing at equality. I also applied
   `realize_of_seven_le` at order eleven and radius 29. These are sufficient radii.
   The checks establish neither sharpness at order seven nor first visits along
   every selected disk word.
7. **Affine returns.** I converted the order-seven section at $1.623576492$ into
   a split chord of positive width. In the reverse direction I retained the lower
   bound on the width and the upper bound of twice the original word count. For
   orders five, eight, ten and twelve, I extracted a one-square affine section
   from `realize_affine_uniform`. Injectivity forces a nonzero direction, so the
   [affine criterion](../../TDCSG/Suspension/Split.lean) gives algebraicity of the
   critical radius. The order-seven upper bound alone does not give an affine
   return at criticality.

Three of the applications can be checked directly in a separate file.

```lean
import TDCSG

open TDCSG TDCSG.Suspension TDCSG.Suspension.Origami Set
open TDCSG.CriticalRadius.IntervalWalk

example : ∃ w : List Letter, ∃ y : ℂ, y ≠ 0 ∧
    ∀ r ≥ (1.623576492 : ℝ), WordValid 7 r w 0 0 ∧ applyWord 7 r w 0 = y := by
  obtain ⟨_, hs, V, W, hv, _, hw⟩ := legalChordRotation_seven
  obtain ⟨w, _, he⟩ := hw 0 (by simp)
  refine ⟨w, (wrappedSpeed 7 : ℂ) * V, mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.1.ne') hv, ?_⟩
  simpa only [Complex.ofReal_zero, zero_mul, zero_add, Int.fract_eq_self.mpr ⟨hs.1.le, hs.2⟩] using he

example : ∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ (dihedral 13).Realized 12 (criticalRadius 12) s :=
  ((dihedral_realized_iff 13 (n := 12) (by decide)).mpr le_rfl).2.2.2

example : FirstHit beta beta (beta * alpha) 3 0 := by
  simpa using beta_digit.forward (u := alpha) ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩
```

## Exact search and project checks

I reran `TDCSG.Suspension.Partial.Search.report` using the compiled
[search module](../../TDCSG/Suspension/PartialSearch.lean). For both orders the
one-row search returned no pairs, with or without inverses. Allowing two rows
gave two pairs per order without inverses and four with inverses. The tuples,
including the two swapped pairs for each order, matched the
[recorded results](suspension-partial.md). This checks reproducibility of the
finite search. The [selected rotation theorems](../../TDCSG/Suspension/Partial.lean)
check the chosen disk words separately. The experiment does not settle minimality
over arbitrary words.

`lake test` passed all 4,654 checks with zero failures. PILean checked 16 animations
with zero engine errors and no label pairs closer than three pixels. The driver tests
the orbit engine and figures. The independent examples and kernel replay exercise
the new Lean declarations.

## Reproduction

From the repository root with dependencies installed, run `lake build TDCSG` and
`lake test`. Save this inventory as `.lake/SuspensionRoots.lean`.

```lean
import TDCSG
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let earlier := [`TDCSG.CriticalRadius.ChordCopy, `TDCSG.CriticalRadius.Nonempty,
    `TDCSG.CriticalRadius.SevenChordCopy]
  let selected (m : Name) := (`TDCSG.Suspension).isPrefixOf m || earlier.contains m
  for m in env.header.moduleNames do
    if selected m then IO.println s!"MODULE {m}"
  for (n, ci) in env.constants do
    let .thmInfo _ := ci | continue
    unless isPrivateName n || n.isInternal do
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      if selected m then IO.println s!"ROOT {m} {n}"
```

The following Bash commands also reproduce the search and check the exported
records in Lean export format 3.1.0.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
d=$(mktemp -d .lake/replay.XXXXXXXX)
printf 'import TDCSG.Suspension.PartialSearch\n#eval TDCSG.Suspension.Partial.Search.report\n' |
  lake env lean --stdin
lake env lean .lake/SuspensionRoots.lean > "$d/roots.log"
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
assert len(roots) == 332 and roots <= theorems, roots - theorems
assert axioms == {"propext", "Classical.choice", "Quot.sound"}
print(len(roots), len(theorems), sorted(axioms))
PY
```

The replay uses Lean's own default kernel. I did not use a second kernel
implementation or replay unused private declarations. These checks establish
acceptance of the formal statements. The relationship to the intended dynamical
systems also depends on the definitions of the sections, returns and word tests.
