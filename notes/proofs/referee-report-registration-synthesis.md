# Independent review of finite disk certification

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The [cycle 23 synthesis](registration-synthesis.md) agrees with the
checked Lean statements. At order five and radius four, each positive
tolerance admits a returning word that localizes the whole closed union to
that tolerance. On the central zero orbit, arbitrarily close distinct sites
can match any fixed depth. A halting adaptive rule using disk bits also gives the same decision
at nearby pairs with the same displacement, with both sites outside any
prescribed locally finite target.

## Independent checks

I inspected the transcript definitions and proofs, rebuilt
`TranscriptTopology`, `Walls` and the `TDCSG` entry point into a
separate output directory, and ran fresh checks through `import TDCSG`
before comparing the synthesis prose. All five proofs in
[RegistrationReview](../../scripts/reviews/RegistrationReview.lean) and all 22
axiom checks in [RegistrationSynthesis](../../scripts/walls/RegistrationSynthesis.lean)
reported only `propext`, `Classical.choice` and `Quot.sound`.
I separately exported the five fresh proofs and replayed them in Lean's
default kernel.

- `marked_zero` supplies a distinct central site arbitrarily close to zero
  with the same records through any prescribed depth. A positive certificate
  can exclude zero at each other site. The singleton itself has no
  positive certificate at zero.
- `critical_zero_plane` checks the neighborhood criterion at critical zero
  with the whole plane as the candidate domain. The critical blind ball
  gives a counterexample to uniform localization on the closed union.
  At four the left-rim control gives a positively certified set that fails
  to be relatively open.
- `twoProbes_accepts_distinct` realizes a signed adaptive rule that queries
  both endpoints and accepts distinct central sites.
  `distinct_halting_collision` preserves any such halting decision on
  distinct, arbitrarily close competitors, both outside the original
  two-site set. The displacement is unchanged and each endpoint moves a
  positive distance.

The off-rim proof at criticality and at four uses the residue class
$1+2b$ for the squared distance, with $b$ an algebraic integer.
The squared radii at both levels are already integral. The depth
obstruction concerns disk membership bits and permits the competing pair
to depend on the run. A quantitative bound on scan length as a function of
tolerance remains open.
[Topology and rim proofs](../../TDCSG/Walls/TranscriptTopology.lean)

## Cycle 23 scope

- **Step 0 and direction 1.** The marking fibre fixes the prototile index
  and support. The uniform disk tests suffice for rigid tile transport,
  and the return-word control cancels even with a rim cut. The patch
  decoder depends on the observed marks. At $5/2$ the placed-side test
  compares a side and unused pairs sharing a transport word. At four
  the transcript theorem applies on the central zero orbit under the
  locally finite target condition.
  [Step 0 review](referee-report-tiling-foundation.md) ·
  [Edge and plate review](referee-report-edge-plate.md)
- **Directions 2, 4 and 11.** The closed common-offset count is at most
  249 on eight sites. The induced distance bound seven concerns binary
  codes with a common radius and fixed address list. The selected nine-site
  rows attain distance three. In `ChartCodeReview` the extra registered
  word uses the list realizing all eight rows and one realized hit.
  The sector obstruction assumes positive mass for every letter in a
  single sector and survives area-null exceptions. The lost-register
  tests check a logical cross term, and `shor_all` checks the logical basis
  change at every word. In the physical orbit model, order discrimination
  concerns all copy counts at one radius at least 680, with one address
  sequence and eight shifts. A positive spacing in even one class bounds
  the count. These difference tests and the registered chart tests use
  distinct data.
  [Chart review](referee-report-chart-code.md) ·
  [Physical support review](referee-report-physical-support.md)
- **Directions 3 and 10.** The four-site crossing test uses one of two
  specified summands on both cuts. The sharp fraction is $1/4$ before
  scaling by the number of summands. The rational residue theorem counts
  distinct phase orders. Its finite sampling budget depends on the degree
  and its field hypothesis matters, as the base-sixteen complex control
  shows.
  [Restricted readings review](referee-report-support-menu.md)
- **Directions 7, 8 and 9.** `CostChordReview.quadratic_failure` checks
  the cubic upper bound and quadratic failure on the same finite signal.
  The upper bound requires absolute summability, as the constant-signal
  control checks. The shared steering lower bound is
  worst-case over target tuples, and the distinct two-center exchange
  gives a two-run obstruction. The chord argument retains the tests of
  zero-exponent blocks. The positive gap in `menu_gap` fixes the menu,
  slope and nonzero chord vector and is uniform over phase and base.
  The algebraicity result at the first radius remains conditional on
  the bounded active record.
  [Mask, steering and chord review](referee-report-cost-chord.md)

The [library manifest](registration-synthesis-roots.txt) lists the 272
public theorem or lemma declarations in the 39 proof-bearing source
modules. The [script manifest](registration-synthesis-scripts.txt)
lists 124 named proofs across 19 scripts. I cross-checked both against
the changes since `a9a0d07`, including integrated drafts. Two additional
scripts, `MaskThree` and `OrbitCrossing`, have unnamed checks. The new
relative links and heading anchors resolve. Ledger launch counts match
the recorded names, and completed turns cover exactly the nine scheduled
directions. Step 0, reviews and synthesis sit outside the rotation.

I also reran the Step 0, chart and cost review scripts. The coordinator
ran the full library build, checked both plate replays and the two
scripts with unnamed checks, and independently exported and replayed
all 396 named theorem bodies in Lean's default kernel. Axiom dependencies
were confined to the three listed above. The coordinator's `lake test`
completed with 4,654 passing tests, zero failures, and 16 animation checks
with zero errors. No label pair was closer than three pixels.

## Reproduction

Run in Bash from the project root with local dependencies installed.
Replay the plate modules separately because both define a `main`.

```bash
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d "$PWD/.lake/registration-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/registration-synthesis-roots.txt
scr=notes/proofs/registration-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#check " $2; print "#print axioms " $2}' \
  "$lib" > "$d/Public.lean"
caffeinate -i lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

mods=$(awk '{print $1}' "$scr" | sort -u)
for m in $mods
do
  caffeinate -i lake env lean -R scripts -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -o "$d/$m.olean" scripts/*/"$m.lean"
done
standalone='TilingPlate OneChartPlate PhysicalSupportReview RegistrationReview'
awk '$1 !~ /^(TilingPlate|OneChartPlate|PhysicalSupportReview|RegistrationReview)$/' \
  "$scr" > "$d/Shared.txt"
for m in $standalone
do
  awk -v m="$m" '$1 == m' "$scr" > "$d/$m.txt"
done
for group in Shared $standalone
do
  names="$d/$group.txt"
  imports=$(awk '{print $1}' "$names" | sort -u)
  awk '{print "import " $1}' "$names" | sort -u > "$d/Controls.lean"
  awk '{print "#print axioms " $2}' "$names" >> "$d/Controls.lean"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Controls.lean"' sh "$d"
  caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" $imports -- $(awk '{print $2}' "$names") > "$d/$group.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$group.ndjson"
done
caffeinate -i lake env lean scripts/walls/MaskThree.lean
caffeinate -i lake env lean --run scripts/tensor/OrbitCrossing.lean
caffeinate -i lake env lean --run scripts/plates/TilingPlate.lean --check
caffeinate -i lake env lean --run scripts/plates/OneChartPlate.lean --check
```
