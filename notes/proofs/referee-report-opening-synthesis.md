# Independent review of what a disk record determines

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I compared the [synthesis](opening-synthesis.md), the topic reviews and
the [research roles](../planning/research-agents.md) with the public Lean artifacts.
The library change from `bda45f2` through `02dbb07` has
[280 newly public theorems](opening-synthesis-roots.txt) from 52 declaring
modules. This includes `Twelfth.cast_sign` and `Twelfth.prefixAux`.
`HingeSpin.even_of_realizes` retained its statement and now uses
`even_of_fibre_signs`. I checked it separately. The 21 scripts through
`a38a14c` include [32 named public theorems](opening-synthesis-scripts.txt)
in 11 scripts. Private helpers, anonymous examples and executable assertions
do not count as roots.

The integrated build passed with unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
`lake test` passed 4,654 engine checks and all 16 animations,
including the three-pixel label separation check.
I ran every script, checked both SVGs byte for byte with `OpeningPlate --check`
and inspected both rasterizations. The labels, closed endpoints, highlighted
contacts and clock comparison agree with the certificates.

I reconstructed both manifests from the source declarations, checked
`getModuleIdxFor?` and the theorem kind through `import TDCSG`, and ran
fresh examples and axiom checks. In each proof export I followed the
`pre` links of `str` and `num` names and checked for a `thm` record with
a proof value at every requested name. The public axiom checks and the
exports use only `propext`, `Classical.choice` and `Quot.sound`.
I verified acceptance by Lean's default kernel in all 14 replay logs,
covering 272 main library roots, two pulse table roots, six pulse
tail roots and all 32 script roots grouped by module.
The two smaller public exports match the checked table and tail files
byte for byte. I also ran a fresh kernel replay of `level_invariant_iff`,
`goldenTwoRims_iff_zero`, `position_iff`, `mask_iff` and `even_of_realizes`.

## Scope of the results

- **Fivefold access.** [PinGerm](referee-report-fivefold-opening.md)
  ties $y+h$ to $\zeta^4h$ for $|h|\le1/1000$. I checked closed access
  and failure of strict access at $|v+h|$. The strict orbit has 40 sites
  there. The all-word conclusion at $62/25$ uses a written induction on
  the separated transition table. At $h=0$, `annulusTargets_mem_orbit_iff`
  gives the common radius for the 312 listed targets from zero with
  separate paths. Crop exhaustion and the 543 local distances of 45–63
  turns use enumeration. For one triple, search gives minima 183 active
  and 52 piecewise, with Lean witnesses. On a different triple,
  `ActiveTrap.separation` and `selective_idle` force selective idling
  at the threshold. The obstruction holds for every $r<5/2$,
  with 21 reachable active triples and a 62-turn physical witness
  throughout $[R,5/2)$. Its optimality remains open.
- **Readings and placement.** [FullTrace.rational_series_eq_iff](referee-report-full-trace.md)
  uses one common rational weight strictly between zero and one, positive
  levels and global conjugation. I checked a principal tie at levels 6
  and 216 at weight $3/7$. The midpoint gap uses the degree of the
  difference. Uniform level statistics factor through prime support.
  At the chosen lcm level the zero at five detects the
  [two-contact criterion](referee-report-golden-levels.md). I checked
  $(14,15)$ and $(14,16)$ on opposite sides. The words may depend on
  the cost bound. `unbounded_mixed_two_rims` preserves both translations
  and signed totals. Contacts count selected words at phase $1-a$.
  `PlacementSeedChecks.same_seed` separates the placement minimum from
  infinitude at that very seed. `nonzero_turns` keeps two left turns
  at $(2,5)$ even though their full rotation acts globally by identity.
- **Spin.** On a strict hinge with one joint and orders above one,
  a zero at two at the lcm level permits odd site permutations.
  A nonzero entry at two at the gcd level permits odd relative masks.
  The [frame comparison](referee-report-lifts.md) of arbitrary hinge
  lifts is written. The separate $(4,2)$ square has two right cycles.
  `relativeSpin_existsUnique` and `relativeSpin_optimal` give all 32
  even masks at ten signed blocks over the shared swap. I checked a
  singleton obstruction and replayed the finite search giving 3,840
  lifts over 120 permutations.
- **Clocks.** [clean_all_iff](referee-report-edge-bands.md) starts at
  cutoff six. The length counts the missing tick, and the two deletion
  positions may differ. The $8t+13$ tails start at $t=5,7$ respectively
  for cutoffs nine and ten. I checked success at $(K,t,L)=(9,3,42)$
  and $(10,7,69)$ and failure at $(10,6,61)$. With three substitutions
  per candidate, `OpeningChecks.eight_iff` gives agreement with the
  smooth decision at every positive length precisely on
  $(-8/225,-24/875]$. `OpeningChecks.nine` gives disagreement at 40.
- **Hidden labels.** [AnonymousGraph.distinct_iff and polynomial_iff](referee-report-tensor-cost.md)
  use a common positive replica count and a fixed rational mixture.
  For nonzero product the minimum is nine distinct states and 16 factors
  at nonzero total, or 17 factors at zero total. Missing colours force ties.
  `FixedEdge.double_eq` gives universal detection at the six column
  positions for nonzero product. If the product is nonzero but the
  total vanishes, every repeated edge works. `transcript_eq` and `probability_gap` concern coloured queries
  under one uniform permutation. Separation at 16 is in law. The
  obstruction to perfect identification through 49 is written.
- **Memory.** [SingleSwap.sharp_dimensions](referee-report-joint-memory.md)
  changes ten to nine on 27 rows when the hidden route exchanges the
  two final labels. The amplitudes must be nonzero and their squared
  norms must sum to one.
  The rank test divides them out. The 1,069-row pruning and mass checks
  are executable. For two known erasures `JointTail.qutrit_root` uses
  one isometry, arbitrary density targets and the unhalved trace norm
  with a maximally entangled reference. I checked that $x\le1/5$
  implies $y>61/100$. For $y=0$ the optimum $(1+\sqrt5)/3$ uses a
  [written reduction](referee-report-survivor-probes.md) and seven
  `QutritBlocks` checks. At fixed Schmidt coefficients $s,t$ of the
  missing direction the bound is attained at $(1+\sqrt{5+8st})/3$.
  The unrestricted optimum remains open.

## How long does a deletion hide a drift class?

Here a record is the **pair of complete word sets**, one per labelled
clock, with no substitutions. I checked in Lean that `full_iff` and
`deleted_iff` give the same equivalence at 40. `deleted_classes`
gives 13 classes. [DriftFirstMerge.first_merge](../../scripts/smoothing/DriftFirstMerge.lean)
proves the first merger at five, witnessed by $-1/10$ and zero.

I also computed all the following counts by exact rational enumeration.
They cover $|\delta|\le1/10$ by a written reduction to the intact
partition. The full table is outside the Lean results.

| Scheduled ticks | Intact | One deletion | Two deletions |
| --- | ---: | ---: | ---: |
| 5 | 3 | 2 | 1 |
| 6 | 3 | 3 | 1 |
| 7 | 3 | 3 | 2 |
| 8–11 | 3 | 3 | 3 |
| 12–13 | 4 | 4 | 4 |
| 14–19 | 5 | 5 | 5 |
| 20–21 | 6 | 6 | 6 |
| 22–27 | 7 | 7 | 7 |
| 28–29 | 8 | 8 | 8 |
| 30–35 | 9 | 9 | 9 |
| 36–37 | 10 | 10 | 10 |
| 38–39 | 12 | 12 | 12 |
| 40 | 13 | 13 | 13 |

1. Sort the two drift endpoints, zero and the ten nonzero cuts of
   [Matches](../../TDCSG/Smoothing/DriftBandsCuts.lean). Include the
   midpoint of every adjacent pair, giving 25 rational probes.
   `full_iff` covers every real drift through length 40. These probes
   meet every intact class at each shorter length, since shortening
   only removes comparisons. Equal intact sets give equal deletion
   sets. The number of classes can therefore only decrease.
2. At each probe $\delta=a/b$ with $b>0$, use periods $p=4,8$ and set
   $q=200bp$, $s=200b+25a$, $w=72bp$. Sort the distinct residues
   $-is,w-is\bmod q$ for $0\le i<L$. Test each such phase and each
   circular gap midpoint, including the gap across zero. At phase
   $u$ read $[(u+is)\bmod q\le w]$. These are all possible words,
   since each bit is constant inside each gap. Double $u,s,q,w$ for
   integer arithmetic throughout.
3. Delete each possible position from every word and take the union
   for each period separately. Repeat for a second deletion. Count
   distinct ordered pairs of the resulting sets at each stage.

One loss merges classes only at five in this range. Two losses merge
classes at five, six and seven. The gap test in `observed_pair_iff`
suggests the next check at 40. With two losses a surviving gap $n$
has three possible original gaps. Test which additional hits exclude
the two unwanted gaps while keeping both deletion positions free.

## Reproduction

Run the shell commands at the repository root with the project toolchain.
The three library batches isolate the large pulse certificates.
The manifest grouping below uses their theorem names.

```sh
set -eu
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG
lake test
d=$(mktemp -d "$PWD/.lake/opening-review.XXXXXXXX")
lib=notes/proofs/opening-synthesis-roots.txt
scr=notes/proofs/opening-synthesis-scripts.txt
awk 'BEGIN {print "import TDCSG"} {print "#print axioms " $2}' "$lib" > "$d/Public.lean"
lake env lean "$d/Public.lean"
awk -v d="$d" '{
  g = "main"
  if ($2 ~ /\.(nine|ten)_small_iff$/) g = "table"
  if ($2 ~ /\.(tailPotential_le|pulse_tailCertificate|order_(nine|ten)_distance_lower|nine_tail_iff|ten_tail_iff)$/) g = "tail"
  print $2 > (d "/" g ".txt")
}' "$lib"
for batch in main table tail
do
  lake env leanexport TDCSG -- $(cat "$d/$batch.txt") > "$d/$batch.ndjson"
  lake env leanchecker --from-export "$d/$batch.ndjson"
done

for m in $(awk '!seen[$1]++ {print $1}' "$scr")
do
  lake env lean -R scripts -o "$d/$m.olean" scripts/*/"$m.lean"
  awk -v m="$m" 'BEGIN {print "import " m} $1 == m {print "#print axioms " $2}' \
    "$scr" > "$d/Check.lean"
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Check.lean"' sh "$d"
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
    sh "$d" "$m" -- $(awk -v m="$m" '$1 == m {print $2}' "$scr") > "$d/$m.ndjson"
  lake env leanchecker --from-export "$d/$m.ndjson"
done
for m in AnonymousGraph FullTrace OddTrace QutritGap SharedClockSpin ThreeEdges
do
  lake env lean scripts/*/"$m.lean"
done
for m in DriftBands DriftSurvivors HingePosition SingleSwap
do
  lake env lean --run scripts/*/"$m.lean"
done
for m in ActiveTrap OpeningPlate TargetEdges TargetTree
do
  lake env lean --run scripts/*/"$m.lean" --check
done
for plate in fivefold-opening drift-bands
do
  rsvg-convert -w 1200 "notes/figures/physics/$plate.svg" -o "$d/$plate.png"
done
```
