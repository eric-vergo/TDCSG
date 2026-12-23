# Independent review of rational character readings and occupation erasures

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

One exact rational value of an ordinary character generating series
identifies the coefficient row, including across moduli. At an
irrational real setting, two distinct rows can coincide. For finite
occupation strings, a known loss retaining distinct survivor words
allows an optimal coherent decoder for the disjoint-support
preparation. A separate rank bound applies to arbitrary mixed
preparations into the source. Whether the same decoder can handle
several possible losses depends on what the receiver learns about
the location. [Character proof](holonomy-rational-row.md) ·
[Erasure proof](physics-zoom-decoder.md)

## Rational readings

For any common positive period $L$, multiplying the convergent
ordinary series by $1-q^L$ produces a finite polynomial starting
with the coefficient at one. The last term is the coefficient at
zero modulo each modulus. The Lean identity includes it, so the
comparison also covers the modulus-one character. If the
coefficients agree on one common period they agree on all natural
numbers. The moduli themselves can differ even for identical rows,
for example the principal characters modulo two and four.

Write $q=a/b$ in lowest terms. Clearing denominators and keeping
the last nonzero coefficient difference $d_m$ shows that
$a^{m-1}d_m/b$ is integral. Bézout removes the numerator. When
$b\ge3$, every conjugate of $d_m/b$ has modulus at most $2/b<1$.
The zero field norm then forces $d_m=0$. The same argument applies
to arbitrary periodic zero-or-root-of-unity tables. At a half,
the periodic blocks $(1,-1)$ and $(0,1)$ give the same value
$1/3$. [Period and series proofs](../../TDCSG/Continuation/RationalRow.lean)

For denominator two, integral half-differences of digits are
either zero or have modulus one. Indeed the two integral halves
$(a-b)/2$ and $(a+b)/2$ multiply to $(a^2-b^2)/4$, where the
denominator-four obstruction applies. The last entries of two
character rows at a common period are idempotents. Their difference
cannot have modulus two, so the last terms agree. Equal parity
makes the difference symmetric in modulus across the remaining
block. The last nonzero difference would have modulus two. Its
reflected first difference cannot be cancelled by the rest of the
finite block, whose scaled tail is strictly below two.

For opposite parities, reversing the block gives
$\sum_{j=1}^{L-1}2^{j-1}(x_j+y_j)=0$. The initial sum is two,
so dividing by two and retaining four terms gives the numerator
$1+(a+b)+2(c+d)+4(a^2+b^2)$ modulo eight. Here $a,b$ are the
two entries at index two and $c,d$ those at index three.
The forward equation, scaled to coefficient one at index two,
would require
$$
 \left|a-b+(c-d)/2+(a^2-b^2)/4\right|
 \le 2\sum_{j=5}^{L-1}2^{2-j}<1/2.
$$
The integral congruence forces at least $3/4$. I checked the
three-digit signing argument by expanding the product of the four
signed sums with leading digit one. The product is divisible by
16 and its conjugate moduli are at most nine. In the local mixed
proof, $a+b=-1$ forces $c=d$ and $|a-b|\ge1$.
At $a+b=1$ the reverse triangle inequality gives the bound after
a row exchange if needed. Otherwise choose $a-b=1$ by exchanging
the rows and project onto the direction of $a$. The tuple
$(-1,0,1,1)$ gives the integral congruence and equality at $3/4$.
It is a witness to sharpness for the four-entry congruence.
[Digit proof](holonomy-digit-norm.md) ·
[Character reflection](../../TDCSG/Continuation/RationalRowCharacter.lean)

I expanded the two collision polynomials independently. At moduli
eight and three the difference has numerator
$t^2(1-t^2-2t^3)$ over $(1+t^4)(1+t+t^2)$.
At modulus 24 the different residue signs at five, seven, thirteen
and twenty-three give the numerator
$2t^5(1-t^2-t^8+t^{18})$ over $1-t^{24}$.
Both pairs are characters with opposite parities. The sign changes
are strict on the stated intervals. The rational theorem makes the
crossings irrational. The field-norm resolution estimate uses
$B=b^L-a^L$ and $C=2\sum_{j=1}^L a^j b^{L-j}=2aB/(b-a)$,
which bounds every conjugate of $B(G_x-G_y)$. The lower bound
$1/(BC^{D-1})$ follows in a common field of degree $D$.
The principal characters at modulus one and a growing prime $p$
give actual gaps $q^p/(1-q^p)$, so no positive gap is uniform
in the modulus. These exact and numerical-resolution statements use
ordinary weights $q^n$. Values at a single Dirichlet argument,
with weights $n^{-s}$, and gluing from the ordinary Mellin strip are
outside this result. [Collision proofs](../../TDCSG/Continuation/RationalRowCollision.lean) ·
[Ordinary Mellin proof](holonomy-cotangent-spectrum.md)

## Erasure and reference tests

The basis permutation splits the actual word into lost and retained
site coordinates. Retained injectivity gives an occupied retained
basis with one vector per row. I checked the partial trace on an
outer product before any logical decoding. The two rows retain their
matrix entry precisely when their lost words agree. The projections
$P_e$ onto the corresponding fibers therefore give the physical
Kraus maps in this basis. There is no added row label. If retained
words collide, several terms can contribute to that same surviving
basis vector and this reduction needs a different channel model.
[Split and trace](../../TDCSG/Physics/ZoomDecoder.lean) ·
[Fiber projections](../../TDCSG/Physics/ZoomDecoderConverse.lean)

The preparation normalizes every letter on pairwise disjoint row
sets and permits complex amplitudes. The nonzero slices indexed
by $(i,e)$ are orthogonal. Their coherent normalized grouping
uses an isometry on that span, extendible with extra ancilla
dimensions. After tracing, each logical matrix entry is multiplied
by $H_{ij}=\sum_e\sqrt{P_i(e)P_j(e)}$, with unit diagonal.
Branches with $P_i(e)=0$ contribute zero. The same grouping
attains the reference fidelity $p^{\mathsf T}Hp$ for every
probability vector $p$ on letters. Any decoder's Stinespring
isometry, projected onto the correct output letter, has a branch
vector of norm at most $\sqrt{P_i(e)}$. The triangle inequality
bounds its projector fidelity by the same formula. The imported
record-radius result gives the center criterion for these
square-root histogram vectors. [Grouping](../../TDCSG/Physics/ZoomDecoder.lean) ·
[Reference bound](../../TDCSG/Physics/ZoomDecoderOptimal.lean) ·
[Record radius](physics-record-radius.md)

The written half diamond formula uses that a pure reference input
has orthogonal components in its distinct logical labels, regardless
of mutual overlaps of the conditional reference states. The
difference matrix on those components is
$\operatorname{diag}(\sqrt p)(\mathbf1\mathbf1^{\mathsf T}-H)
\operatorname{diag}(\sqrt p)$, traceless with at most one positive
eigenvalue. For a unit Rayleigh vector $u$, the entries
$\sqrt{p_i}|u_i|$ sum to at most one. The middle matrix is entrywise
nonnegative, so the quadratic form is at most its maximum over
probability vectors. Taking both the input weights and the Rayleigh
vector from a maximizing probability distribution attains the
bound. The projector converse gives the same lower bound against
every decoder. In particular identical histograms give exact
recovery, disjoint histograms for $k$ letters give $1-1/k$, and
a pair of histograms gives $(1-H_{01})/2$.

Every composed Kraus branch $T=D P_e A$ has rank at most the
fiber size $b_e$ and at most the logical dimension $k$. Factoring
through an orthonormal range basis gives the trace bound
$|\operatorname{tr}T|^2\le\operatorname{rank}(T)\|T\|_F^2$.
Trace preservation gives total branch weight $k$ before
division by $k$ on the maximally mixed input. The reference
projector gives half diamond error at least $1-B/k$ for
$B=\max_e b_e$. This permits arbitrary mixed encodings into the
source, and one known loss has a perfect code of dimension $B$
using a largest fiber. A probability $\delta$ in singleton fibers
gives at least $\delta(1-1/k)$ error even if other fibers have
full logical rank. Empty branches and $k=1$ agree with these
formulas. The spatial crop still needs its own retained-separation,
counting and tie arguments. [Rank and singleton bounds](../../TDCSG/Physics/ZoomDecoderConverse.lean)

## Which locations require a flag

A classical flag allows separate decoders at its distinct values.
If several routes share a value, exact recovery requires joint
scalar overlap for every pair of Kraus maps in its branch family,
including pairs from different locations. The cross terms follow
by taking inner products of the decoder's recovered letter and
environment tag, and the same Gram matrix of tags gives the
converse. Histograms at individual locations control the
within-location terms. In the three-bit example, each of the
first two single-site losses is exactly correctable when known.
Packing their survivors together and discarding the location
gives the same fair syndrome and a fair logical bit flip. The
two logical basis states now have identical output, forcing error
at least one half. Discarding the syndrome attains that bound.
Those two losses require distinct flag values or equivalent
accessible location information for exact correction in the
packed model. [Three-bit proof](../../TDCSG/Physics/ZoomDecoderLocation.lean)

For a fixed controlled superposition with accessible coherent
location register, $(s,x)$ labels the orthogonal retained rows.
Grouping at fixed letter and lost pattern can mix those locations,
so the relevant histogram is pooled over locations. If the
location itself carries a quantum input, the joint input label
$(s,i)$ needs matching histograms across the joint alphabet.
If the receiver has a common addressed bank outside every
candidate loss, restricting to that bank gives the channel for
erasing its complement. A known larger disk containing all
candidate losses supplies such a bank under the stated routing
model. This proves a transfer to bounded location uncertainty when
the larger disk satisfies the spatial estimates. The anonymous
three-bit result by itself identifies no incompatible loss pair
in the fivefold crop. [Controlled routing and tie test](physics-zoom-decoder.md)

## Independent controls

I enumerated 262 real character rows at levels one through 80 and
evaluated them exactly at $1/2$, $2/3$ and $3/7$. At each setting
there were 99 repeated values beyond the first in their buckets.
Every repeat was the same sequence over the common period. I
checked multiplicativity of the four collision rows over their
entire residue rings and compared their generating functions with
the displayed factorizations at three rational inputs. Exact
arithmetic in the Gaussian and Eisenstein integer rings gave
respectively eight and 32 local tuples satisfying the mixed
congruence over their roots of unity and zero. The minimum squared
norm of the scaled prefix $4P$ was nine in both. These are finite
controls on the general digit proof.

I also summed the exact partial traces for every one of the four
logical matrix units and all 16 entries of the packed retained
matrix. All 64 entries matched the stated fair-flip channel.
Both known losses had four distinct survivor words and each
letter had the two erased bits with equal probabilities. The
square-window tie control has two distinct retained words under
both conventions. The closed convention isolates a lost $11$
reading on the tie line. A common positive transverse shift
makes both lost words $10$, changing the off-diagonal multiplier
from zero to one.

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/continuation/RationalRow.lean
caffeinate -i lake env lean scripts/physics/ZoomDecoder.lean
```

The library and all 23 examples built in 11,340 jobs. The 20
unused-tactic warnings come from the existing critical radius
proofs for orders eight and twelve. All 4,654 self-tests passed,
and the animation check found no errors or label collisions in
16 animations. Both scripts passed.
Fresh clients compiled through `TDCSG`, `TDCSG.Continuation`
and `TDCSG.Physics`, and through the direct topic modules
`RationalRowCollision` with `DigitNormMixed` and
`ZoomDecoderConverse` with `ZoomDecoderLocation`.
The continuation cases include a level-one comparison at a half,
a cross-level ordinary series at $2/3$, the sharp mixed bound and
the fixed-level collision. The physics cases include known-loss
recovery of an off-diagonal entry, the anonymous collision and
a zero-rank branch for an impossible lost word.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

```lean
  let selected (m : Name) :=
    ["TDCSG.Continuation.DigitNorm", "TDCSG.Continuation.RationalRow",
      "TDCSG.Physics.ZoomDecoder"].any fun stem ↦ m.toString.startsWith stem
```

| Module suffix | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `DigitNorm` | 17 | 1 | 0 | 0 | 0 |
| `DigitNormMixed` | 3 | 0 | 0 | 0 | 0 |
| `RationalRow` | 5 | 0 | 0 | 0 | 0 |
| `RationalRowBasic` | 5 | 1 | 0 | 0 | 0 |
| `RationalRowCharacter` | 5 | 1 | 0 | 0 | 0 |
| `RationalRowCollision` | 2 | 0 | 0 | 0 | 0 |
| `RationalRowHalf` | 6 | 0 | 0 | 0 | 0 |
| `ZoomDecoder` | 19 | 19 | 1 | 1 | 1 |
| `ZoomDecoderConverse` | 7 | 2 | 0 | 0 | 0 |
| `ZoomDecoderLocation` | 7 | 3 | 0 | 0 | 0 |
| `ZoomDecoderOptimal` | 8 | 2 | 0 | 0 | 0 |
| Total | 84 | 29 | 1 | 1 | 1 |

All 116 roots passed `#check` and `#print axioms` through the
corresponding imports. Lean 4.36.0 accepted the 387,685,953-byte
export from an empty environment. Every root matched its
declaration kind. The export includes 42,761 theorems,
11,017 definitions, 998 inductive types, 1,095 constructors,
1,000 recursors and two opaque declarations. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`. The new sources
and scripts contain no proof placeholders, native decision
shortcuts or additional axioms. I checked the added links and
anchors, parsed all eleven role files and checked the portable
goal byte for byte.

The rational test supplies distinct eigenvalues to a tensor
readout once the regular action and its character lines have
been identified. The decoder converse gives a different test
for how much information a spatial observation can preserve.
A discriminating next test is to compute the cross-location
Kraus overlaps for two translated losses in an actual crop with
the survivors packed in a common port.
