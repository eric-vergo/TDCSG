# Referee report on holonomy and tensor kernel checks

Authors Eric Vergo and OpenAI GPT-6.3 Astra

## Scope

I checked the [continuation](../../TDCSG/Continuation.lean) and
[tensor](../../TDCSG/Tensor.lean) results through the compiled
[public library](../../TDCSG.lean) with Lean 4.36.0. I wrote the umbrella imports and
made local style fixes in three bridge modules and two spectral modules. Those fixes
included giving explicit witnesses for nonempty finite types. I was independent of
the original proof authors.

I compared source filenames with the umbrella imports and with the modules loaded by
Lean. Every one of the 50 new source modules is reachable. I selected public theorem
records by their **defining module**, which covers nested namespaces. The 318 records
include all 251 explicitly named public theorems found by tracking namespaces in the
source. The remaining 67 include generated equations, structure lemmas and instances.

| Module family | Source modules | Public theorem records |
| --- | ---: | ---: |
| `TDCSG.Continuation.Bridge*` | 7 | 73 |
| `TDCSG.Continuation.Polynomial*` | 3 | 28 |
| `TDCSG.Continuation.FiniteHolonomy` | 1 | 22 |
| `TDCSG.Tensor.*` | 39 | 195 |
| Total | 50 | 318 |

## Applications

All **40 independent examples** in a separate Lean file with only `import TDCSG` passed.
I checked the following boundary cases and consequences.

1. [Path fullness](../../TDCSG/Continuation/Bridge.lean) holds at the inner fivefold
   contact, fails at the outer contact and holds one unit above the universal infinitude
   threshold at order seven. At the fivefold exit, both base and value stay in the open
   union throughout a path. The last element lies over a point of the analytic hull
   where the element has lost strict realizability.
2. The polynomial tests transport the identity along any path. They give uniqueness at
   the target, reversal after squaring and a return over the path followed by its reverse.
   A square-root branch starting with value one changes over a loop. No pullback by a
   motion of the base gives that endpoint. For power returns of order six I derived
   divisibility of six by the orbit size and existence of a twelfth-power invariant.
3. In [finite holonomy](../../TDCSG/Continuation/FiniteHolonomy.lean) the common domain
   consists of germs lifting along every loop in the chosen family. I checked that the
   constant germ one has a singleton orbit, that an integral germ has a minimal polynomial splitting over
   its distinct returns, and that a nonzero quadratic relation over the fixed algebra
   bounds the orbit by two and is divisible by the minimal polynomial. An infinite
   orbit forces every annihilating polynomial over that algebra to be zero.
4. The fivefold exit has strict pair value zero at contact, positive closed pair value
   equal to its hull value, and positive strict pair value one unit above contact.
   The Gaussian integral gives zero for the strict pair at contact. I checked that the closed
   and hull orbit weights agree and recovered the strict weight
   $5-\sqrt{5}+4\tan(\pi/5)$. The corner loop preserves a bit germ while including the
   primitive loop among the gain constraints forces the phase tensor to vanish.
5. If the $4 \times 4$ identity is the sum of a matrix with entries in $\frac12\mathbb Z$
   and a matrix with entries in $2\mathbb Z$, the first has rank at least two. The corresponding two-site
   approximation with two wire terms and zero energy error forces their alphabet sizes
   to sum to at least two. I also tested rectangular matrix products and block sums.
6. Two-site calibration works at separated and coincident sites. I applied the
   [three-site counterexample](../../TDCSG/Tensor/SpectralFailure.lean) at alphabet size
   two over the rationals and 257 over the two-element field. At size two over the
   complex numbers I derived two summands with cut value one each whose sum has cut
   value strictly greater than three. The integrated cut value therefore fails this
   bound even though individual spectral points satisfy a sum inequality.

Two sample checks can be repeated in a fresh Lean file.

```lean
import TDCSG

open TDCSG.Tensor TDCSG.Continuation.AnalyticPath Polynomial

example : ∃ (z : Fin 3 → ℂ) (D : Fin 3 → Type) (_ : ∀ i, Fintype (D i))
    (A B : (∀ i, D i) → ℂ), cutValue z A = 1 ∧ cutValue z B = 1 ∧ 3 < cutValue z (A + B) := by
  obtain ⟨z, D, h, A, B, hδ, hA, hB, _, hlt⟩ := lineFailure ℂ (q := 2) (by decide)
  have he : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num [he] at hA hB
  rw [hA, hB, max_self, hδ] at hlt
  exact ⟨z, D, h, A, B, hA, hB, by linarith⟩

example (Γ : LoopFamily 0) (a : Γ.common) (p : Γ.fixed[X])
    (hp : p ≠ 0) (ha : aeval a p = 0) (hd : p.natDegree = 2) :
    (Γ.orbit a).Finite ∧ (Γ.orbit a).ncard ≤ 2 ∧ minpoly Γ.fixed a ∣ p := by
  obtain ⟨hf, hle⟩ := Γ.finite_and_ncard_le a hp ha
  exact ⟨hf, hle.trans_eq hd, (Γ.aeval_eq_zero_iff_dvd a p).mp ha⟩
```

## Kernel replay and project checks

I ran `#print axioms` for every requested name and verified the resulting list of names.
I exported those roots with their transitive dependencies from `TDCSG` using
`leanexport` 3.1.0. Decoding the name indices in the JSON lines gave 47,287 distinct
theorem names, including **all 318 requested roots**. The printed dependencies and the
exported axiom records gave exactly `propext`, `Classical.choice` and `Quot.sound` in
aggregate. The default Lean kernel accepted the complete export from an empty environment
with exit status zero.

The Lean additions passed `git diff --check`. Scanning them found no `sorry`, `admit`,
`native_decide`, unsafe code or new axiom declarations. The final `lake build TDCSG`
completed successfully. Its only warnings were 20 existing unused tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.

The first test invocation left no result, so I ran the complete driver again.
`lake test` exited successfully with 4,654 checks passed and zero failed. PILean
checked 16 animations with zero engine errors and no label pairs closer than three
pixels. This driver exercises the existing orbit engine and figures. The examples
and replay above exercise the new library.

## Reproducing the checks

Run `lake build TDCSG` and `lake test` from the repository root with the project's
toolchain and dependencies installed. Save this inventory as `.lake/HolonomyRoots.lean`.

```lean
import TDCSG
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let selected (m : Name) := (`TDCSG.Tensor).isPrefixOf m ||
    ["Bridge", "Polynomial", "FiniteHolonomy"].any fun stem ↦
      m.toString.startsWith ("TDCSG.Continuation." ++ stem)
  for m in env.header.moduleNames do
    if selected m then IO.println s!"MODULE {m}"
  for (n, ci) in env.constants do
    let .thmInfo _ := ci | continue
    unless isPrivateName n || n.isInternal do
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      if selected m then IO.println s!"ROOT {m} {n}"
```

Use Bash for the following commands. The Python decoder reads the name, theorem and
axiom records in Lean export format 3.1.0.

```bash
set -e
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
d=$(mktemp -d .lake/replay.XXXXXXXX)
lake env lean .lake/HolonomyRoots.lean > "$d/roots.log"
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
assert len(roots) == 318 and roots <= theorems, roots - theorems
assert axioms == {"propext", "Classical.choice", "Quot.sound"}
print(len(roots), len(theorems), sorted(axioms))
PY
```

This check uses Lean's own kernel. I did not run a second kernel implementation or
replay unused private declarations. The checks establish that Lean accepts the stated
propositions. Assessing their mathematical scope also requires reading the definitions
and hypotheses.
