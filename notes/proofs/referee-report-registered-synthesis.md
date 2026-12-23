# Independent review of registered observations

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

The cycle 14 [synthesis](registered-synthesis.md) passes review. On Lean 4.36.0,
`lake build TDCSG` passed and a fresh `import TDCSG` exposed all 40 changed library
modules below the umbrella since `3ee583b`, including the two fivefold marker
modules. Build warnings came from the existing `Eight` and `Twelve` modules.
`lake test` reported 4,654 engine checks passed, 16 animations checked without
error and zero label-spacing violations. The untracked height work was outside
the review.

## What the comparisons establish

- **The registered tick.** `separation_iff` uses all admissible widths and
  phases for hard orders 3–8 and independently chosen logistic phases for
  orders 3 and 6. Under the strict sweep bound, separation of the hard orders
  together with smooth ambiguity occurs precisely at negative drift, budget
  at least three and length $8t+7$. `masked_iff` fixes the witness phases.
  At positive drift the single-tick masks at 30 and 29 give opposite results
  at budget three. The extension to equality in the sweep bound is a written
  argument. [Lean comparisons](../../scripts/smoothing/RegisteredSynthesis.lean)
- **The registered letter.** `pooled_bounds` applies at order eight in the
  radius-$1/10$ patch, with a positive disk radius. It requires one word per
  assignment, simultaneously transporting the labelled probes and preserving
  the full spin fibre at each. The joint and one-probe bounds exclude different
  controls at block budgets three and four. They are necessary conditions.
  The $1/D$ squared Frobenius norm concerns one conditional average before
  erasure. The five-block sensor acquisition uses the tangent registration.
  The radius-128 spin construction has conditional placements and a separate
  clearance bound. [Memory](../../TDCSG/Physics/MemoryBudget.lean) ·
  [Sensor](../../TDCSG/Physics/SensorBlocks.lean) ·
  [Spin](../../TDCSG/Physics/SpinIsolation.lean)
- **A return window.** Equal slopes and a repeated centre word give the
  quantitative gap, while equal words suffice for the closed cover. The
  53-turn registration was replayed on an upper witness. The exclusion of a
  sevenfold limiting triple on a mixed critical ray assumes the specified
  return modulus and all three tests in that window. Occurrence on the
  critical ray remains open. [Return checks](referee-report-return-gap.md)
- **The recorded route and colour.** The fivefold theorem separates the
  specified directed match when the read site is occupied in each record.
  The replay at depth 84 and radius 12 confirms that the two extra ports
  lower the same-sample error floor from three to zero. Transfer errors
  persist. The route replay gives nine distinct packed outputs for both
  identical and reversed packings. The Lean capacity bounds give nine and
  five hidden dimensions respectively for that cell at two positive route
  probabilities, with nine when the route is supplied. The byte-to-matrix
  identification is computational.
  [Fivefold replay](walls-golden-additions.md#two-extra-ports-on-the-same-orbit) ·
  [Route review](referee-report-route-overlap.md)
- **The arithmetic labels.** The sixteen-entry contraction separates the
  two groups of order 49. Its minimality remains open. The half-weight reading
  recovers fourth- or sixth-root rows up to global conjugation, allowing
  independently selected alphabets. The twelfth-root evaluator returns
  `(512, 0)` for surviving opposite-parity assignments with the simultaneous
  zeros at two excluded. Recovery for this broader alphabet remains open.
  [Arithmetic review](referee-report-half-torsion.md)

## Proof replay

| Batch | Roots | Coverage |
| --- | ---: | --- |
| `arithmetic-routes` | 8 | Half-weight recovery, seventh-root tensor and route overlap |
| `motion-pulses` | 20 | Tangent sensor, spin isolation and indexed hard pulses |
| `drift` | 8 | Exact logistic indices and signed cutoff |
| `return-gap` | 11 | Centre-word counts, closed cover and mixed bridge |
| `memory` | 12 | Pooled matching, erased block and hidden route |
| `fivefold-crop` | 9 | Markers, coordinates and four strict training paths |
| Synthesis script | 3 | The three named downstream comparisons |

I ran fresh axiom checks for all 68 [library roots](registered-roots.txt).
Sixty-seven use `propext`, `Classical.choice` and `Quot.sound`.
`TDCSG.Five.EvenMarkers.witness_crop` uses `propext` alone. I independently
decoded the six library exports and the separate synthesis export. Each
listed root has a theorem value and each stream contains only the three
standard axioms. All seven checker logs show acceptance by Lean's kernel.
I reran the kernel checker on the existing nine-root crop export and
re-elaborated the synthesis script with its three axiom checks. This reviews
the listed roots and their dependencies using Lean's kernel. It leaves
unlisted declarations and the computational replays outside this proof replay.

The route, bridge, spin, memory and indexed drift checks also passed. I
reproduced the twelfth-root count and the finite marker scores through depth
168. The signed-cutoff script reproduced the checked-in SVG byte for byte.

### Reproduce from the repository root

Run in Bash with the pinned Lean toolchain and the workspace dependencies
available. The manifest groups exports to limit the size of each stream.

```bash
set -euo pipefail
lake build TDCSG
lake test
manifest=notes/proofs/registered-roots.txt
run=$(mktemp -d .lake/registered.XXXXXXXX)
{
  printf 'import TDCSG\n'
  awk '{print "#print axioms " $2}' "$manifest"
} > "$run/Axioms.lean"
lake env lean "$run/Axioms.lean" > "$run/axioms.log"
while IFS= read -r batch; do
  names=()
  while IFS= read -r name; do
    names+=("$name")
  done < <(awk -v batch="$batch" '$1 == batch {print $2}' "$manifest")
  lake env leanexport TDCSG -- "${names[@]}" > "$run/$batch.ndjson"
  lake env leanchecker --from-export "$run/$batch.ndjson"
done < <(awk '!seen[$1]++ {print $1}' "$manifest")

lake env lean --root=scripts -o "$run/RegisteredSynthesis.olean" \
  scripts/smoothing/RegisteredSynthesis.lean
lake env sh -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  shift
  exec leanexport RegisteredSynthesis -- "$@"
' _ "$run" TDCSG.RegisteredSynthesis.separation_iff \
  TDCSG.RegisteredSynthesis.masked_iff TDCSG.RegisteredSynthesis.pooled_bounds \
  > "$run/synthesis.ndjson"
lake env leanchecker --from-export "$run/synthesis.ndjson"
```
