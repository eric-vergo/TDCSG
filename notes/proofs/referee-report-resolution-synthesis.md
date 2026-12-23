# Referee report on the resolution synthesis

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I independently checked cycle 19 at `9d1fb83` against `e2e2ed0`.
I inspected the Lean definitions and proofs and ran fresh tests through
`import TDCSG` before consulting the [synthesis](resolution-synthesis.md),
the scripts and the five specialist reviews. The claims agree with the
checked hypotheses.

- **Principal ties and disk orders.** `approaches_iff_primes` allows the
  two levels to vary with the prefix and either orientation of each pair.
  The numerical necessity test uses both $x\le19/25$ and $x-t<t^B/9$.
  Prime replacement keeps the support-size bound and improves the crossing
  when the odd support changes. The least larger level and degree hold
  below $0.758652$. The same minima occur for the admissible order pairs
  $(307444891294245705,5)$ and $(8,8)$. I tested counts $(3,8)$ at degree
  ratio $3/2$ with four further ties, excluded a common count of three,
  and checked the forced divisibility at 37. In `disk_iff` all these
  degree and count conditions concern the two chosen levels.
  [Arithmetic review](referee-report-resolution.md)
- **Boundary and Penrose transport.** `common_limits` and `seed_limits`
  identify derived sets above the first fivefold radius. The anchors are
  cofinite in each infinite closed orbit there. A critical infinite
  orbit can have no anchor. The window price $T(c)+\rho$ is attained
  for a fixed physical disk of positive radius, with one fully active
  word per displacement. The critical affine lens test additionally
  requires an active centre word when the nominal centres align.
  I checked the unit physical disk at deflation two and the exclusion
  of a 51-site axial barrier at the tenfold overlap threshold.
  Uniform sufficiency of 52 remains open.
  [Lens review](referee-report-lenses.md) · [Crossings review](referee-report-crossings.md)
- **Quartic orders and smooth twists.** The quartic conclusion uses field
  membership of the irrational slope. Attainment in the mixed model
  is equivalent to bounded prefix conjugates. The result at order seven
  still needs its short-shift rank hypothesis. For a smooth twist,
  integer relations modulo one determine simultaneous forward closure.
  My half-turn example excludes a quarter-phase target. The two-centre
  resonant control uses linear profiles. The separate logistic example
  meets the independence hypothesis at one centre.
  [Crossings review](referee-report-crossings.md)
- **Graph gaps and quantum recovery.** At zero total the graphs through
  degree 17 read a common invariant. The degree-18 separation of distinct
  unordered triples at equal invariant requires a nonzero product.
  Existence of such a rational pair remains open. The marker bound
  applies to the maximally mixed input on ten logical dimensions, over
  isometries and complete joint decoders. The one-mode optimum fixes
  the test and decoder. The second mode strictly improves it for
  positive guess error in the stated range. The sharp coefficient over
  all isometries and decoders remains open.
  [Recovery review](referee-report-modes.md)
- **Spin and word cost.** The six-site exchange fibre has 256 lifts of order
  four and 768 of order eight. The squared phases admit a section. On the
  seven-site hinge I checked an even mask missed by two of the shortest
  block routes. The formal counts give 64 masks at seven signed blocks
  and three at eight individual turns. The later first appearances
  of 22, 32 and seven masks are finite search results, which I reran.
  [Spin review](referee-report-spin-words.md)

## Verification

`lake build TDCSG` passed. `lake test` passed 4,654 engine checks and
all 16 animations, with no labels closer than three pixels. I ran all
20 changed scripts. The two SVGs reproduced byte for byte and rendered
at 1600 × 940 with their evidence labels visible.
[Fivefold lenses](../figures/physics/fivefold-lens-price.svg) ·
[Principal prime price](../figures/physics/principal-prime-price.svg)

I matched all 351 [library roots](resolution-synthesis-roots.txt) and
151 [script roots](resolution-synthesis-scripts.txt) to the full names
of the authored public theorems and inspected the corresponding
theorem-value records in all 20 accepted export batches. The only
exported axioms were `propext`, `Classical.choice` and `Quot.sound`.
My separate proof export of 12 fresh examples and eight library roots
also passed Lean’s default kernel. The eight library roots cover sharp
arithmetic prices, critical lenses, graph separation, quantum recovery
and the square exchange histogram.

The tracked diff is confined to Lean, scripts, notes, figures and role
briefings. `git diff --check` passed. I parsed all eleven role TOMLs,
checked their routing across all ten directions and checked local
links and anchors in the 33 changed Markdown files. The portable
goal has 3,538 characters.

## Reproduction

Run from the repository root. These commands retain proof bodies for
the named roots during replay.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d "$PWD/.lake/resolution-review.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
lib=notes/proofs/resolution-synthesis-roots.txt
scr=notes/proofs/resolution-synthesis-scripts.txt

awk 'BEGIN {print "import TDCSG"} {print "#print axioms " $2}' "$lib" > "$d/Public.lean"
lake env lean "$d/Public.lean"
caffeinate -i lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Library.ndjson"

for m in $(awk '!seen[$1]++ {print $1}' "$scr")
do
  lake env lean -R scripts -o "$d/$m.olean" scripts/*/"$m.lean"
  awk -v m="$m" 'BEGIN {print "import " m} $1 == m {print "#print axioms " $2}' \
    "$scr" > "$d/Check.lean"
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Check.lean"' sh "$d"
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" "$m" -- $(awk -v m="$m" '$1 == m {print $2}' "$scr") > "$d/$m.ndjson"
  caffeinate -i lake env leanchecker --from-export "$d/$m.ndjson"
  rm "$d/$m.ndjson"
done

lake env lean scripts/physics/LiftSpan.lean
lake env lean --run scripts/smoothing/SquareExtension.lean
lake env lean --run scripts/plates/ResolutionPlate.lean --check
for m in fivefold-lens-price principal-prime-price
do
  rsvg-convert -o "$d/$m.png" "notes/figures/physics/$m.svg"
done
~~~
