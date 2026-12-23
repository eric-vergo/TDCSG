# Optimal recovery after losing one bit of the golden encoder

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For the [triangular encoder](golden-leak.md) with $m\ge1$ and
$n\ge24m-12$, let $L_k$ be the minimum Bell failure after the known
loss of site $k$. The receiver keeps all other sites. The encoder
is fixed before the site is chosen, and the decoder may depend on
the site. Each supported word occurs on the same golden return path.

For $m\ge6$, the worst singleton loss satisfies
$$
\frac{1}{4m^4}\ \le \max_{0\le k<n} L_k\ \le \frac{1}{m^4}.
$$
The lower bound holds at every $k<2m$, and $L_k=0$ exactly at
$k\ge2m$ for all $m\ge1$. The finite maximum is attained.
See `inverse_fourth`, `worst_site`, `bellLoss_ge` and
`bellLoss_eq_zero_iff` in [GoldenBell.lean](../../TDCSG/Tiling/GoldenBell.lean).

## The receiver

Write $x_{i,e}$ for the survivor vector obtained from logical letter
$i$ by conditioning on erased bit $e$, and let $p_{i,e}=\|x_{i,e}\|^2$.
The four vectors are orthogonal by the singleton branch Gram test.
On their span, map each $x_{i,e}$ to
$\sqrt{p_{i,e}}\,|i\rangle|e\rangle$. This is the isometric image of
the normalized branches, with a zero vector mapped to zero. The
orthogonal residual is sent isometrically to the failure summand,
which has zero weight on the encoded inputs. The decoder acts on
the surviving register alone.

After tracing out the syndrome and the erased bit, the channel fixes
the diagonal matrix units and multiplies the off-diagonal ones by
$c_k=\sum_e\sqrt{p_{0,e}p_{1,e}}$. The same multiplication applies
entrywise in the presence of any untouched reference. See
`exists_decodes`, `Decodes.matrix_units` and `Decodes.reference` in
[GoldenBellDecoder.lean](../../TDCSG/Tiling/GoldenBellDecoder.lean).

For the Bell projection, each erased bit contributes the squared
norm of the sum of the two projected decoder amplitudes, divided
by four. The norm cannot exceed
$\sqrt{p_{0,e}}+\sqrt{p_{1,e}}$ by projection contraction and the
triangle inequality. The exhibited decoder makes both amplitudes
nonnegative multiples of the same syndrome coordinate and attains
the bound. This gives
$$
L_k=\frac{1-c_k}{2}
   =\frac14\sum_e (\sqrt{p_{0,e}}-\sqrt{p_{1,e}})^2.
$$
See `loss_le_infidelity`, `Decodes.infidelity_eq`, `bellLoss_eq_sum`
and `bellLoss_eq_coherence`. This is entanglement infidelity for
the maximally mixed logical input in Schumacher's convention.
[Schumacher, *Sending entanglement through noisy quantum channels*](https://doi.org/10.1103/PhysRevA.54.2614).

## Positive branch probabilities

At fixed site $k$, the bit is a difference of rounded positions at
$(k-t)\alpha$ and $(k+1-t)\alpha$. Rounding means the floor on one
side of a cut and the ceiling minus one on the other. Summing the
bits at $t,t+1,t+2$ telescopes to a rounded difference across
$3\alpha\in(1,2)$, so both bits occur. The interval starting at
$\lceil m/2\rceil$ contains $\lfloor m/3\rfloor$ such disjoint triples
inside the middle half of the weight diagram. Each selected cut
has weight at least $1/(2m)$, and $\lfloor m/3\rfloor\ge m/4$ for
$m\ge6$. This gives $p_{i,e}\ge1/8$ uniformly.

Rationalizing the square-root differences bounds each squared
difference by twice the squared bit gap. The gap has modulus
$1/m^2$ at every $k<2m$, and the general Bell converse bounds the
failure below by one quarter of its square. See `exists_word_bit` in
[GoldenBellTriples.lean](../../TDCSG/Tiling/GoldenBellTriples.lean)
and `probability_eq_sum`, `probability_lower`, `abs_gap_eq`
and `bellLoss_le` in [GoldenBell.lean](../../TDCSG/Tiling/GoldenBell.lean).

## Consequences by written argument

The matrix-unit identity expresses the attained channel as a mixture
of the identity and conjugation by $Z=\mathrm{diag}(1,-1)$, with
phase-flip probability $L_k$. On any state and untouched reference
the trace distance to the input is at most $L_k$, since the identity
part cancels and trace distance is at most one between states.
A Bell input saturates this bound. For any decoder, measuring the
Bell projector bounds the trace distance below by its Bell failure.
This gives the same optimum in worst-case trace distance over
reference states. The trace-distance argument is written, while the
matrix-unit identity it uses is checked in Lean.

The leading coefficient can also be obtained by summation by parts.
Write $r(x)=\operatorname{round}(x)-x\in[-1,0]$ for the applicable
endpoint convention. For the bit at site $k$ and cut $t$, its
difference from $\alpha$ is $r((k+1-t)\alpha)-r((k-t)\alpha)$.
The triangle weights vanish at $0$ and $2m$. Summation by parts
gives $m$ coefficients $1/m^2$ and $m$ coefficients $-1/m^2$,
each multiplying a rounding error in $[-1,0]$. Thus the one-bit
probabilities on both sides differ from $\alpha$ by at most $1/m$
uniformly in $k$ and $n$. For $k<2m$, rationalization yields
$$
m^4 L_k=\frac14\sum_e
   \frac{1}{(\sqrt{p_{0,e}}+\sqrt{p_{1,e}})^2}
   \ \longrightarrow\ \frac{1}{16\alpha(1-\alpha)}.
$$
The convergence is uniform on the affected sites and therefore
holds for the maximum too. The limiting constant is a written
result. The maximizing site at a given finite $m$ remains open
in this analysis.

## Replay

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true scripts/tiling/GoldenBell.lean
```

The [downstream script](../../scripts/tiling/GoldenBell.lean) imports the
public tiling umbrella. It checks $m=6,n=132$, a longer register
with the last affected and first blind sites, a converse with a
one-label environment, a degenerate cut at $m=1$, and an
off-diagonal entry with a three-dimensional reference. Its axiom
checks return `propext`, `Classical.choice` and `Quot.sound`.
