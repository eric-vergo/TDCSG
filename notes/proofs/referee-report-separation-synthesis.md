# Referee report on the separation synthesis

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## What the checks establish

- With both orders above one, a fixed level gives the positive divisors of the diagonal residue count. A fixed rational principal reading allows every positive count supported on its primes. The field degree then recovers the level. I checked level 16, where count four is possible and count 16 is excluded. At exceptional weights, `contrast_ratio` chooses the levels and weights together. The degrees may be equal and arbitrarily large. The numerical ceiling on both degrees gives fewer than $4D^2$ ties for inequivalent rows. For 105 versus 22 I replayed the Lean proof of exactly two ties. For 105 versus 104 I recomputed the integer signs and verified the written Descartes argument for one simple tie. The latter Lean certificate establishes the coefficient signs. [Synthesis](separation-synthesis.md) · [Degree certificates](../../scripts/reviews/DegreeBoundReview.lean) · [Two-tie proof](../../scripts/reviews/PrimeReadingsReview.lean)
- The pin cut needs forty sites, including for some targets with infinite endpoint price. The reverse supremum is the smaller target seed threshold. Finite access requires an unrestricted word from the moving anchor and is then attained at the pin threshold. The uniform crop cutoff precedes the perturbation, and the same displacement word applies to any two bounded cyclotomic coordinates with that difference. Universal exactness of fivefold cuts is equivalent to the descent condition and remains open. The spelling reduction preserves spin on originally active inputs. Its attainment theorem still needs a size or frame bound on near-minimizers. [Pin theorems](../../TDCSG/Continuation/SeparationSynthesisPin.lean) · [Descent and spelling review](referee-report-compression-descent.md)
- The necklace plate distinguishes the eight-site forward barrier from the lack of a reverse finite barrier. The crossing plate shows the original sign brackets and uses the correct difference orientation. The sharper first bracket is supplied by the separate proof. At forty ticks the first merger occurs at twenty deletions for the two labelled sets of possible survivor words. A single received pair is a different experiment. [Plates](separation-plates.md) · [Clock review](referee-report-barriers-clocks.md)
- The two-square bridge compares full fibre maps and transports the five-slot obstruction on the moving spin line. The written obstruction to a multiplicative choice of lifts is valid. In smooth time order $BABAA$ is three transpositions. Each lift has total exponent four modulo eight, so no lift squares to the identity. My independent enumeration found 1,024 preimages, with 256 of order four and 768 of order eight. The distinct quarter-turn and half-turn register reproduced all 3,840 lifts and the maximum cost difference of four. [Frame proof](physics-hinge-frames.md) · [Bridge and cost replay](../../scripts/reviews/FramesCostReview.lean)
- The three tensor gaps recover rational weights up to permutation when the first candidate has nonzero product. I checked that zero-product candidates all give the same three gaps. The qutrit bound is the unhalved decoupling error with density targets and one perfect cut. The two-positive-error minimum remains open. On the reflected 27 rows the exact dimension is nine with arbitrary normalized nonorthogonal pure flags and ten with basis flags. I checked the written dimension-ten bounds $p_*h^2/64000$ and $p_*h^2$ on the optimal entanglement infidelity at overlap magnitude $h$ and smaller route probability $p_*$. They also bound the optimal worst-case half trace norm with a reference. The full-crop extension uses compactness for its lower constant and separately replayed pruning and mass certificates. [Mixture and flag review](referee-report-cost-flags.md) · [Qutrit review](referee-report-perfect.md)

## Verification

I built `TDCSG`, elaborated fresh examples through `import TDCSG`
and ran all 19 changed scripts. My `lake test` run passed 4,654 engine
checks and all 16 animations, including the three-pixel label spacing.
The independent drift sweep through length 12 agreed with the existing
sweep through 64. Both SVGs reproduced byte for byte and rendered with
their labels and legends visible. The full 1,069-row swap replay also
passed.

I checked the [library manifest](separation-synthesis-roots.txt) against the 362 authored public theorems and the [script manifest](separation-synthesis-scripts.txt) against the 86 named script proofs. I matched the manifests to the proof-bearing exports and checked their axiom inventories. Only `propext`, `Classical.choice` and `Quot.sound` occur. Lean’s default kernel accepted all 13 export batches. My fresh export replay accepted 13 roots, including five independent public-import examples.

## Reproduction

Run these commands at the repository root. The exports retain proof bodies for the named roots.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG
lake test
d=$(mktemp -d "$PWD/.lake/separation-review.XXXXXXXX")
lib=notes/proofs/separation-synthesis-roots.txt
scr=notes/proofs/separation-synthesis-scripts.txt

awk 'BEGIN {print "import TDCSG"} {print "#print axioms " $2}' "$lib" > "$d/Public.lean"
lake env lean "$d/Public.lean"
lake env leanexport TDCSG -- $(awk '{print $2}' "$lib") > "$d/Library.ndjson"
lake env leanchecker --from-export "$d/Library.ndjson"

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

for m in DegreeBalance DriftTwoChecks LiftCost QutritBlocks QutritPerfect
do
  lake env lean scripts/*/"$m.lean"
done
for m in FramesCostReview HingeFrames SingleSwap
do
  lake env lean --run scripts/*/"$m.lean"
done
lake env lean --run scripts/smoothing/DriftTwoSweep.lean 64
lake env lean --run scripts/plates/SeparationPlate.lean --check
~~~
