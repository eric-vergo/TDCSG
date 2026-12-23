# Independent review of finite free-word separation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The formal block bounds and the written sharpness argument pass review
in their stated settings. At orders eight and eight, radius 128 and
target patch radius $1/10$, exact frame matching of the free ball through
length 20 requires at least 2,610 signed blocks in one of the two
substitutions. A fixed block budget and a fixed number of probes force
collisions at sufficiently large depth, even if the sites and words
are chosen anew. [Finite freedom](physics-finite-freedom.md)

## Counting observations on actual disk words

`block_frame` follows the closed disk tests in multiplication order.
An active signed power preserves the distance to its centre on each
turn. An inactive generator fixes the bundle point, so its inverse
and all powers also fix it. Each active block rotates the translation
part by a common-order root and adds the centre times one minus that
root. Its size contribution is at most two at every cyclotomic
embedding, regardless of the signed exponent. The seed need not lie
in the field. Points outside the ball of radius $r+1$ are fixed.
[Signed block proof](../../TDCSG/Physics/FiniteFreedomFrame.lean)

In `block_gap`, equal slopes cancel the seed. The physical embedding
and its conjugate are distinct for $P\ge3$ and each contributes the
same modulus to the norm. The other factors give the exponent
$\varphi(P)/2-1$ in the reciprocal gap. Each coordinate grid cell has
width half that gap. Coordinates in a common pair of cells differ by
a sum strictly below the gap, including when an endpoint is on a grid
boundary. At each probe the code has its own root label, since actual
branches can differ across the tuple. The planar code has $P$ slope
labels and the spin code has $2P$ phase labels. `matching_bound` uses
the first spin basis vector to force phase one, then packs only the
prescribed targets. [Packing proof](../../TDCSG/Physics/FiniteFreedomPacking.lean)

`freeBall_card` includes the identity once. Spelling a negative free
letter literally reverses and negates the disk blocks, preserving the
length budget and the lifted permutation. Thus `free_ball_cost` and
`spin_ball_cost` apply at budget $kD$. `eventual_collision` quantifies
over all words and probe placements after fixing orders, radius, block
budget and the number of probes. `no_free_fibres` rules out an orbit
with trivial stabilizer on any finite tuple of complete spin fibres.
The result permits different collisions at different tuples. Global
faithfulness of a substitution and existence of a free subgroup
remain separate questions. [Free ball](../../TDCSG/Physics/FiniteFreedomBall.lean) ·
[Cost and collision theorems](../../TDCSG/Physics/FiniteFreedom.lean)

## Sharpness for separately chosen words

The written lower bound applies at admissible orders with $r>25$.
Multiplication by the common root preserves the phase-one translation
group by conjugation with a Bézout word. The nonzero left correction
factor therefore gives a dense subgroup inside it. A small nonzero
step $\delta$ in that subgroup gives independent real directions
$\delta$ and $\zeta\delta$. For each addition the fractional
coordinates lie in $[0,1)$ before rounding, so each floor correction
has at most two possible values. Each actual increment is a difference
of two points of norm below $2|\delta|$ and has norm below $4|\delta|$.
Consequently it has an active phase-one spelling from zero at radius
25. From each intermediate point `Active.shift` increases that radius
by less than $2|\delta|$, which keeps every test strictly inside the
same radius $r$. Independence of the first $\varphi(P)$ powers of
$\zeta$ makes the free choices of the final $\varphi(P)-2$ coefficients
distinct after rounding.
[Written construction](physics-finite-freedom.md#sharpness-for-separate-words) ·
[Uniform replay](../../TDCSG/Walls/MixedSpelling.lean)

At order eight I checked the rounding separately in exact coordinates.
For $\zeta=e^{-\pi i/4}$, the two higher basis vectors have coordinates
$(-1,\sqrt2)$ and $(-\sqrt2,1)$ in the basis $(1,\zeta)$. Integer square
roots checked 1,089 distinct points for coefficients from zero through
32, with four increments. This checks the geometric rounding. The
uniform spelling uses the written argument above. The construction
chooses each word separately, with increments depending on the current
site. The remaining cost question is to compile those floor corrections
on a grid with a common pair of substituted words. The same test would
also quantify a restricted case of simultaneous spin matching in the
[memory construction](physics-surplus-memory.md).

## Verification and replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake build TDCSG.CriticalRadius.ActiveTripleItinerary
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/physics/FiniteFreedom.lean --check
```

The library and 23 example modules built in 11,976 jobs with 20
existing unused-tactic warnings in the eightfold and twelvefold
critical-radius modules. All 4,654 self-tests passed. The engine checked
16 animations with zero errors and zero label gaps below three pixels.
Fresh clients built through the direct,
physics and umbrella imports. They instantiated the bound for the
actual mixed-order matching at $(4,10)$ and radius 128, checked
arbitrary signed single-block exponents, and distinguished a full
spin turn from the empty word on the closed rim at radius one. Both
words have identical planar actions. The clients also checked
one-probe planar collisions and two-probe spin collisions with
one exterior site.

The [script](../../scripts/physics/FiniteFreedom.lean) proved the depth-20
block obstruction and the depth-100 three-probe obstruction. An
independent integer search reproduced all six rows. At budget eight
and depth 1,000 the bounds require at least 32 plane probes or 31 full
spin probes. These are necessary counts from the inequalities.

The script also checks a recurrence inequality for an injective
active frame ray. A common word of $k+1$ disk symbols gives the two
sites a diameter upper bound from `ActiveTriple.site_bound`.
Equal starting slopes and centres make the physical distance equal
to the modulus of the pulled-back test difference. Injectivity of
the frames makes that difference nonzero. The cyclotomic size bound
uses twice the difference of the start indices. This checks one
recurrence constraint from the same norm method.
[Itinerary diameter](../../TDCSG/CriticalRadius/ActiveTripleItinerary.lean) ·
[Test differences](../../TDCSG/CriticalRadius/MixedFrameGapRay.lean)

For the [empty-environment recipe](referee-report-tetrahedron.md#verification-and-replay),
select defining module names beginning with `TDCSG.Physics.FiniteFreedom`.
All 17 public roots passed `#check` and `#print axioms` and matched their
exported names and kinds. They comprise 15 theorems and two definitions,
including the generated equation theorem for `siteBound`. Lean 4.36.0's
default kernel accepted the 388,960,662-byte export from an empty
environment. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. The four modules and script use no proof placeholders,
native decision shortcuts or new axioms.

All eleven role files parsed with their expected names. I checked 475
local links and role pointers, including the article and role index
anchors. The portable goal matched byte for byte.
