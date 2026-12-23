# Stable inversion of the base-512 samples

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $S$ retain at least ten of the 24 indices $0\le t<36$ with $3\nmid t$.
Inputs have zero constant term and degree at most eight. On the attainable
readings over $E=\mathbb Q(\zeta_3)$, the coefficient inverse is Lipschitz
**exactly when $S$ meets at least four residues modulo nine**. This is also
the criterion for injectivity over $\mathbb C$.
[PhaseStability.stable_iff and complex_injective_iff](../../TDCSG/Continuation/PhaseStability.lean)

Each row contains four positions. Thirteen survivors therefore always
suffice. The threshold is sharp even among masks permitting exact recovery
over $E$. The twelve positions in rows $5,7,8$ meet both classes modulo
three and admit an exact decoder, yet every such decoder is discontinuous
at every attainable reading. More generally this holds for all mixed
three-row masks of size at least ten by `exact_but_discontinuous` and
`nowhere_continuous`. For masks contained in a single class modulo three,
the [phase pencil](phase-distance.md) gives an exact collision over $E$.

## Uniform estimate

Write $L=\log 512$ and $s_t(p)$ for the sample at mode $t$. With four
occupied rows and at least ten positions, [coefficient_bound](../../TDCSG/Continuation/PhaseStabilityRecovery.lean)
gives, for complex inputs,
$$
\max_i |p_i-q_i| \le 54\,000\,000\,000\, L\max_{t\in S}|s_t(p)-s_t(q)|.
$$
The estimate compares two inputs on the same known mask. If both fit a
noisy record within $\eta$, the sample difference is at most $2\eta$.
Unknown replacements of readings require a separate error model.

For a difference polynomial with readings bounded by $\delta$, put
$e=L\delta$. If every row is incomplete, the
[four-pair certificate](phase-distance.md) bounds the coefficients at
$3,5,6,7$ by $768000e$. The same bound holds with a complete row.
Indeed the remaining positions contain a pair in another row since
$4+5<10$. Put $z_n=\exp(-2\pi i\log n/L)$ and $x_s=z_2^s$.
In the complete row $s$ the four scaled samples form a transposed
Vandermonde system with nodes $1,z_3^9,z_5^9,z_7^9$.
Their separations are at least $1/2$ by the existing rounded powers.
Cramer's rule bounds $p_5,p_7$ and $p_3+x_sp_6$ in modulus by
$24\cdot 2^6e$. In the other row $r$, subtract the pair. The multiplier
of $p_3+x_rp_6$ has modulus at least $1/2$ for each possible separation
$9,18,27$. The distinct ninth roots have separation at least $1/3$,
so these two linear forms control $p_3,p_6$ separately.
[Separation estimates](../../TDCSG/Continuation/PhaseStabilityBounds.lean) ·
[row_pair_bound](../../TDCSG/Continuation/PhaseStabilityRows.lean)

Removing the four bounded contributions leaves
$p_1+p_2x_s+p_4x_s^2+p_8x_s^3$ bounded by $3072001e$ at four distinct
phases. A second Vandermonde estimate costs at most $24\cdot 3^6$.
The uniform constant above rounds up. The same reasoning works with
only eight samples when a whole row, an external pair and two further
rows are present.

## Arbitrary eighth coefficient

On any finite set of natural modes meeting at most three residues modulo
nine, choose a monic cubic vanishing at all occupied phases. Its
coefficients, in order at indices $1,2,4,8$, give a complex null input.
Scale it to the desired change of eighth coefficient in $E$. Approximate
only the first three entries over the dense embedded field. All phase
powers have modulus one, so errors below $L\varepsilon/3$ suffice.
Thus every positive sample tolerance around **any** valid input allows
**every** value of the eighth coefficient in $E$.
[complex_kernel and prescribe_eighth](../../TDCSG/Continuation/PhaseStabilityObstruction.lean)

The [public tests](../../scripts/continuation/PhaseStability.lean) include the sharp
thirteen-position guarantee, the eight-position design and modes outside
the original window. They passed through `import TDCSG` with warnings as
errors. Axiom checks reported only `propext`, `Classical.choice` and
`Quot.sound`. The best uniform constant, the classification below ten
positions and the effect of bounding coefficient height remain open here.
