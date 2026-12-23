# Independent review of sampling, registration and joint occupation

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the Lean changes from `5e76c3a` through `f909744`. I inspected
definitions, hypotheses and proofs, rebuilt the affected library and ran
downstream checks before comparing the [synthesis](correlation-synthesis.md)
with the five specialist reviews. I found no remaining discrepancy in the
claims checked below. The [seven independent tests](../../scripts/reviews/CorrelationSynthesisReview.lean)
use `import TDCSG` alone.

## What the arithmetic samples decide

The observations are residues of the Dirichlet quotient, multiplied by
$\log b$. The value assigned by division at a zero denominator carries no
information. The punctured germ distinguishes a removable singularity from
a simple pole. The Mellin transform has a separate gamma factor.
[Analytic and mask controls](referee-report-mask-poles.md)

* `good_iff_below_base` fixes an algebraic real input in $(0,1)$ and
  an integer starting index. Even restricting the algebraicity test to
  polynomials of degree below $b$ detects precisely the good positive
  strides. In the reverse direction the witness may depend on the
  start. The same witness works for every permitted input.
* `good_thirty_six` gives exactly the odd strides at base $36$.
  `missed_pole` checks $X-X^6$ directly. Every nonnegative even mode
  is removable and the order at mode one is $-1$. In contrast,
  `decode_small_heads` recovers each total from scaled residues at
  any positive stride $d$ when the candidate set contains every surviving
  head and each candidate satisfies $0<m$ and $m^d<b$. Here the powered
  heads themselves are distinct heads, so ordinary node separation
  suffices.
* For cancellation one needs a count bound. For the stated decoder one
  supplies the candidate set. The [centered test](../../TDCSG/Continuation/MahlerStride.lean)
  uses index zero and conjugation. The [sharpness example](../../scripts/continuation/CorrelationSynthesis.lean)
  varies the base. Rational rank is computed modulo the algebraic reals.
  The [error estimate](../../scripts/continuation/CorrelationPrecision.lean) uses
  absolute errors in the scaled data. Nearest-integer reduction of
  $d\log_b(n/m)$ may produce $m^d b^l>D^d$, but the log-gap proof
  needs only the smaller integer bounded. The rounding consequence
  assumes exact interpolation and a known common denominator.

I checked the outside comparisons against
[Arreche and Zhang, Definition 4.1 and Proposition 4.2](https://arxiv.org/pdf/2202.09805#page=10)
on coefficient sums along power chains and
[Batenkov, Remark 2.12](https://arxiv.org/pdf/1308.0753#page=7)
on ambiguity after raising nodes to a common power. Neither comparison
establishes priority for the arithmetic criterion.

## What a pair measures

`anchor_mass` gives unit mass to the offset density
$1_{K_r}(-x)/|K_r|$ for $r>R$, where $K_r$ is the closed physical
window. In `pair_read` the occupation test at zero repeats the
indicator in this density. Reflection turns the remaining product into
the indicator of the placement body for $\{0,a\}$. Thus for a weight-zero
label $a$, `uniform_pair_read` identifies the limiting fraction of
occupied anchors with the joint read at $0,2P(a)$, uniformly in eligible
seed, chart and crop centre. This equality fixes the density.

The [chart tests](referee-report-chart-patch.md) distinguish an exact
occurrence from this limit. At four the tip pair identifies the
exceptional orbit despite its zero frequency. Placement at $s<r$ puts
a disk of radius $r-s$ in the acceptance body and gives the stated
positive lower bound. Registration uses a common translation, the
specified direction of inclusion and the strict noise threshold.
[Richard, Theorem 1](https://arxiv.org/pdf/math-ph/0302049#page=4)
gives the related density formula for regular model sets.

The [area tests](referee-report-area-pair.md) require disjoint compact
essential supports for the separated single-site upper bound. Two-site
uniqueness requires distinct radii and holds up to area-null sets.
For an arbitrary qubit encoding, the logical pair is fixed before
choosing the separation or erasures. Confidence is conditional on a
hit, as in [Croke et al.](https://arxiv.org/pdf/quant-ph/0604026#page=1).
The illustrated posterior of one and the equal-prior hit probability
of at most $1/18$ are consistent. The example supplies no uniform
positive lower bound on hit probabilities across encodings.

## Other comparisons

* [Exponential matrices and steering](referee-report-gram-sweep.md).
  The rectangular bound uses distinct sites in each list, more than
  twice as many columns as rows, and a common denominator. The result
  for six real exponentials is irrationality, as distinguished in
  [Waldschmidt's article](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/EID.pdf#page=4).
  Eight opposite readings suffice after entry into the specified open
  region. The proof supplies no entry length or common word length.
  Product-topology density allows coincident targets from distinct
  inputs. Area preservation obstructs sequential collapse.
* [Phase fibres and word margins](referee-report-phase-margin.md).
  The phase-table criterion assumes full symmetric positions and
  the specified normalization. Reversing a cycle with unchanged phase
  can change its fibre. Realizing the turn system geometrically is
  separate. The mixed-word bound protects skipped letters as well
  as active ones, with length counted in letters. Its depth dependence
  leaves the first sevenfold radius unsettled.
* [Weighted masks](walls-mask-power.md). The bound includes the chosen
  tap weight and uses a global residual and a summable input. The
  sharp two-tap exponent does not settle the general case. The
  [small-value argument](referee-report-mask-poles.md) applies
  [Bownik and Speegle, Theorem 2.1](https://arxiv.org/pdf/1206.1657#page=3)
  with $n+1$ terms. I checked the claimed counterexample to the
  printed $C_1=1/2$ in [Lawton, p. 572](https://elib.sfu-kras.ru/bitstream/2311/125575/1/Lawton%2b.pdf#page=2).
  The maximum modulus of $1/4+e^{it}$ is $5/4$, so at $u=3/2$
  the density is one while the proposed bound is $3/4$. This is a
  written check. Priority and any subsequent corrections remain
  unverified.

## Verification

I rebuilt 43 new modules and five aggregates, including `TDCSG`, in a
private search path. Only unchanged local dependencies were reused.
All 48 modules are reachable by public imports. I matched the
[251 library theorems](correlation-synthesis-roots.txt) and
[168 script theorems](correlation-synthesis-scripts.txt) against their
source declarations, looked up the library results through `import TDCSG`
and compiled all 19 scripts against the rebuilt library.

Lean's default kernel accepted two independent exports, one containing
the library roots and one containing all the script roots together.
Their dependency closures contained 60,219 and 61,266 theorem records
respectively, with type and proof expressions present. I also matched
the names with the coordinator's exports, axiom reports and kernel
acceptance logs. The only axioms found were `propext`, `Classical.choice`
and `Quot.sound`. The ordinary build log contains unused-tactic warnings
in the unchanged `Eight.lean` and `Twelve.lean`. My `lake test` run
passed 4,654 checks and all 16 PILean animations with no errors or
label gaps below three pixels.

Both [figures](correlation-plates.md) reproduced byte for byte and
rendered legibly. I independently enumerated the first four label
coordinates from $-8$ through $8$, fixing the fifth by weight zero.
I compared squared physical and internal distances by integer arithmetic
in $\mathbb Z[\sqrt5]$. The four fields contained 295, 363, 139 and
139 sites. Direct projection using fifth roots of unity matched all
936 plotted positions within 0.05 SVG units per coordinate. I checked
the added-site colours, the one and seven fully contained links, the
two probe centres, reflection, the two chord lengths and the fourfold
lens enlargement. Rounding is confined to the drawings and labels.

I checked the local links in the changed notes, the research brief,
map and agent guide, and parsed the eleven role files. I checked the
primary comparisons cited here without conducting a novelty search.

## Reproduction

Run in Bash from the repository root with local dependencies installed.
The commands use the ordinary build and a temporary directory for the
downstream modules and both kernel replays.

~~~bash
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
d=$(mktemp -d "$PWD/.lake/correlation-review.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
lib=notes/proofs/correlation-synthesis-roots.txt
scr=notes/proofs/correlation-synthesis-scripts.txt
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
  echo "import $m" >> "$d/Controls.lean"
done
awk '{print "#print axioms " $2}' "$scr" >> "$d/Controls.lean"
caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Controls.lean"' sh "$d"
caffeinate -i lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' \
  sh "$d" $mods -- $(awk '{print $2}' "$scr") > "$d/Scripts.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/Scripts.ndjson"
caffeinate -i lake env lean --run scripts/plates/CorrelationPlate.lean --check
for plate in marker lens
do
  rsvg-convert -w 1260 -o "$d/$plate.png" "notes/figures/physics/correlation-$plate.svg"
done
~~~
