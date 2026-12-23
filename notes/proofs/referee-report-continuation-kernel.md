# Referee report on the continuation library and kernel checks

Authors Eric Vergo and OpenAI GPT-6.3 Astra

**Verdict.** Lean 4.36.0 accepted all 508 requested theorem roots and their dependencies in
a fresh kernel replay. The compiled [top-level library](../../TDCSG.lean) exposes every
module in [Continuation](../../TDCSG/Continuation). All 20 independent applications through
`import TDCSG` passed.

## What the replay covers

I integrated the [umbrella](../../TDCSG/Continuation.lean) and wrapped long lines in five
modules. I did not write the proofs under review. I compared the 59 source filenames with
the public imports and with Lean's loaded module names. Both comparisons were exact.
I selected theorems by their **defining module**, so the check includes nested namespaces
and declarations whose names differ from the module name.

| Defining modules | Public theorem roots |
| --- | ---: |
| `TDCSG.Continuation.*` | 481 |
| `TDCSG.Family.CollisionIsolation` | 7 |
| `TDCSG.Supercritical.CoreTransfer` | 2 |
| `TDCSG.Supercritical.FiveCover` | 3 |
| `TDCSG.Supercritical.Necklace` | 15 |
| Total | 508 |

The continuation count includes all 351 explicitly named public theorems found by reading
the source declarations with their enclosing namespaces. The other 130 include equations,
instances and constructor lemmas. I included every public theorem in the four existing
modules that changed, including those whose statements stayed the same.

I ran `#print axioms` for each name and compared the output with the requested set.
I then used `leanexport` 3.1.0 to export the same roots from `TDCSG`. Decoding the name
indices gave 46,540 distinct theorem names including all 508 roots. Both the printed
dependencies and the exported axiom records gave exactly `propext`, `Classical.choice`
and `Quot.sound` in aggregate. The default Lean kernel accepted the export from an
empty environment with exit status zero. Scanning the Lean additions against the base
found no `sorry`, `admit`, `native_decide`, new axiom declarations or unsafe code.
`git diff --check` passed on the Lean changes.

## Applications through the public import

I tested the following consequences in a separate Lean file. They exercise the distinction
between a global motion label, its effect at a single seed and extension across an overlap.

1. At order five, fullness holds at $\sqrt5-1$ and fails at $2$. Completeness fails at
   $2\sqrt{4-\sqrt5}$ and holds at $4$. At order seven, fullness holds at the secant
   threshold and one unit above the universal infinitude threshold.
2. At the inner fivefold radius the strict corner orbit is a singleton while the closed
   orbit has eight points. The outer strict corner orbits have eight and twelve points
   at orders five and seven. At order seven the forward exit is active at the outer
   radius, has exactly that infimal cost and misses the strict orbit. The inverse exit
   at order six reaches a strictly fixed point outside the strict corner orbit.
   This exercises the distinction between the hypotheses of `necklace_exit_radius`
   and `necklace_inverse_exit` in [Experiments](../../TDCSG/Continuation/Experiments.lean).
3. At the fivefold outer contact the left turn belongs to the analytic hull but its
   source lies outside the strict domain. At radius four the strict domain contains
   a ball about zero of radius greater than three that no single realizing word covers.
   Here [strict realization](../../TDCSG/Continuation/GermDomain.lean) requires a word
   at some smaller radius, while [the hull](../../TDCSG/Continuation/AnalyticHull.lean)
   also allows extension across connected open overlaps.
4. At radius two a nonzero linear Taylor coefficient obstructs path independence at the
   fivefold corner. The surface of each analytic element is second countable, while the
   entire space of elements is not. The moving square root gives two different germs
   over the same centre.
5. In the tangent example there is a word giving the prescribed translation with cost
   strictly between $9/10$ and $91/100$. In the reflection example no word attaining the
   prescribed endpoint realizes its infimum. These examples concern the specified
   auxiliary systems. They supply no counterexample for two finite cyclic rotations.

## Build and tests

`lake build TDCSG` completed successfully. Its only warnings were 20 existing unused
tactic warnings in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.

I independently ran the [experiment script](../../scripts/continuation/ContinuationExperiments.lean).
All 27 lines matched the [recorded output](continuation-experiments.md) exactly, including
the reverse searches excluding the source for 20 of 20 twice-improved order-ten motions.
This checks reproducibility of the computation. The orbit counts marked with `+` are
lower bounds for the unbounded search. The numerical output is outside the kernel replay.

`lake test` passed all 4,654 orbit engine checks with zero failures. PILean checked 16
animations with zero errors and no label pairs closer than three pixels. This driver
exercises the existing orbit and figure code. The Lean applications and replay above
check the continuation results.

## Reproducing the replay

From the project root, with the pinned Lean toolchain and dependencies installed, run
`lake build TDCSG` and `lake test`. Save this inventory as `.lake/Roots.lean`.

```lean
import TDCSG
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let touched := [`TDCSG.Family.CollisionIsolation, `TDCSG.Supercritical.CoreTransfer,
     `TDCSG.Supercritical.FiveCover, `TDCSG.Supercritical.Necklace]
  for m in env.header.moduleNames do
    if (`TDCSG.Continuation).isPrefixOf m then IO.println s!"MODULE {m}"
  for (n, ci) in env.constants do
    let .thmInfo _ := ci | continue
    unless isPrivateName n || n.isInternal do
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      if (`TDCSG.Continuation).isPrefixOf m || touched.contains m then
        IO.println s!"ROOT {m} {n}"
```

Run this block in Bash. It selects the theorem names from the inventory and exports
their transitive dependencies. The name decoder below uses the Lean 4 export format
version 3.1.0.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
d=$(mktemp -d .lake/replay.XXXXXXXX)
lake env lean .lake/Roots.lean > "$d/roots.log"
awk '/^ROOT / { print $3 }' "$d/roots.log" | LC_ALL=C sort -u > "$d/names"
( echo 'import TDCSG'; sed 's/^/#print axioms /' "$d/names" ) > "$d/Axioms.lean"
lake env lean "$d/Axioms.lean" > "$d/axioms.log"
lake env leanexport TDCSG -- $(cat "$d/names") > "$d/roots.ndjson"
lake env leanchecker --from-export "$d/roots.ndjson"
python3 - "$d" <<'PY'
import json, sys
from pathlib import Path

d = Path(sys.argv[1])
roots = set((d / "names").read_text().splitlines())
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
assert roots and roots <= theorems, roots - theorems
assert axioms == {"propext", "Classical.choice", "Quot.sound"}
print(len(roots), len(theorems), sorted(axioms))
PY
```

Inspect `$d/axioms.log` for the individual dependency lists. The replay checks
proof terms with Lean's own kernel. I did not use a second kernel implementation
or replay unused private declarations. It verifies the formal statements and
their dependencies. Whether each definition models the intended mathematical
question requires a separate reading of those statements.
