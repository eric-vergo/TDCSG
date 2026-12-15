# Independent review of recovery with a fixed surplus of slots

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [written exponent proof](physics-surplus-memory.md) passes review.
For fixed $c=m-2e>0$ and phases in a fixed group of $L$th roots, the construction
attains every $K=o((m/\log m)^c)$ with vanishing half diamond error.
The converse $(1-2\epsilon)K\le m^c$ includes mixed encoders on the
specified local alphabet. The exponent at fixed $0<\epsilon<1/2$ is $c$.

## Where coherence matters

[Joint matching](../../TDCSG/Physics/SurplusMemorySpin.lean) realizes
each finite choice of distinct targets inside the patch in one word.
Averaging a name present on just one side of a matrix unit costs the
factor $D_0^{-1/2}$ before loss. Selecting a pure component preserves
a bound on the mean deficit over cuts. Its reference can be biased.
The two decoder dilations put their blanks on opposite sides, leaving
at most $m^c$ central coordinates. The normalized projection marginals
give the reciprocal weights in `crossSlice`, and
[`two_cut`](../../TDCSG/Physics/SurplusMemoryCut.lean)
also handles a zero projection.

Conversely, erase $000$ from $0001222$ and $0000012$. Both have
odd counts on all three names. Their cross term survives the trace,
but measuring the remaining support separates $1222$ from $0012$.
The proof controls the mass outside full support on both sides.
On the retained vector the measured set is fixed. Any choice of
inverse names differs from the true inverse by a simultaneous
permutation, which fixes each orbit column. This also covers output
sites outside the patch by the global phase and permutation law.

## One channel for every input

The count estimate bounds the projected survivor purity without
renormalization. Multiplying by the erased and reference dimension
$Kd^e$ gives squared trace norm error at most $(1+o(1))K/d^c$ in mean
for the centered projected output. The Gaussian angle derivative and
$\|V\|\le\sqrt K$ give Lipschitz constant $2\sqrt{2\pi K/D}$.
The exponent $D/(Km^2)$ dominates $m+K^2\log(mK)$, so the same
matrix works for all cuts and net points. The trace test on product
inputs controls every singular value before replacing them by one.

For each cut, separation against the positive cone gives a single
decoder contraction for all densities. Completing the contraction
and discarding its auxiliary output costs at most $\sqrt\eta$ in half
diamond distance for erased plus reference trace norm error $\eta$.
If the isometry loses squared norm at most $\beta$ on the bad event,
comparison on both sides of the support measurement adds at most
$2\sqrt\beta$. These bounds are uniform in the word.

## Arbitrary phases and limits

The positional construction gives $K=o(m^{c/2})$. For fixed erased
counts in the deviation range, the extension factor $\exp(-jU/e)$
varies by $o(1)$ in logarithm on the typical set. The exceptional tail
beats the polynomial cost of conditioning. With $q/3$ surviving
ordinary copies the collision exponent is at least $(1-o(1))l/18$,
sufficient for the stated $l/20$. The readout needs only the
surviving set and the marker identity.

The separate rank obstruction for a uniform erased target requires
a pure encoded pair. For $K=m=3$, one loss and counts $(1,1,1)$,
a mixed encoder that discards its input and prepares the uniform
mixture of six strings gives each erased-letter block $I_3/9$.
Its rank is three while $S_x=2$. This channel destroys the logical
state. The example limits the rank test alone.

I rechecked [the public module](../../TDCSG/Physics/SurplusMemory.lean)
with Lean and specialized `sector_moment` to two letters, two slots on
each side and modulus two. Each required residue has two completions.
Lean also checked the two odd-count records and the rank of $I_3/9$.
The axiom checks for `joint_matching`, `word_phase_of_dvd`,
`sector_phase`, `uniform_tail`, `sector_moment` and `two_cut` gave
only propositional extensionality, choice and quotient soundness.
The channel, concentration, marker estimates and asymptotics remain
written arguments. The logarithmic gap and the zero-error rate remain open.
A next test is whether a coherent decoder can preserve cross terms
between different surviving sets when $d$ exceeds $m/\log m$.
