# A single real reading for twelfth-root characters

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a Dirichlet character of positive modulus, write
$K(χ)=\sum_{n\ge1}χ(n)2^{-n}$. Suppose every nonzero value of each
of two characters is a twelfth root of unity. **Equality of the real
parts of $K$ is equivalent to equality of the rows on all natural
indices up to a single global conjugation.** The moduli may differ.
See [Twelfth.lean](../../TDCSG/Continuation/Twelfth.lean),
`RealThermal.Half.Twelfth.kernel_eq_iff` and `series_eq_iff`.
For other rational weights in the open unit interval,
`rational_eq_iff` needs no alphabet hypothesis.

## The two integer tests

[Encoding](../../TDCSG/Continuation/TwelfthCode.lean) uses a primitive
twelfth root $ζ$. Write the trace $w+\bar w=A+Bz$, with
$z=ζ+\bar ζ$, $z^2=3$, $|A|\le2$, $|B|\le1$. The
[carry proof](../../TDCSG/Continuation/TwelfthCarry.lean) separates
these coordinates by irrationality after clearing a common period.
It handles level one separately. For either coordinate $x,y$ of
the rows, `prefixes` gives integer carries starting at zero,
$$
 F_i=2F_{i-1}+x_i-y_i,\qquad 2R_i=R_{i-1}+x_i\pm y_i.
$$
Reflection uses plus for opposite character signs at $-1$ and minus
for equal signs. The strict bounds are $|F_A|<4$ and $|F_B|<2$.

**Opposite signs.** At odd $i\ge3$ the phases at $i+1$ are known
from the factors $2,(i+1)/2$. Combining two steps fixes
$$
 x_i+y_i\equiv -R_{i-1}-2(x_{i+1}+y_{i+1})\pmod4.
$$
The [search](../../TDCSG/Continuation/TwelfthSearch.lean) indexes the
169 phase pairs by the two residues, giving 16 lists. After index 12
a fresh prime cannot occur in a later composite through 24, so only
its trace matters. The kernel checks the lists and the search by
`decide +kernel`. [Soundness](../../TDCSG/Continuation/TwelfthSound.lean)
gives `obstruction` at 24, even using the forward bounds only at even
indices. Two zeros at index two give even moduli, covered by
[the even-level result](holonomy-real-thermal.md).
The [test script](../../scripts/continuation/Twelfth.lean) checks a local witness
through 23 with forced rational carry $-4$ at 24. This concerns the
finite tests only. The count of 512 assignments at 23 remains an
[experimental replay](../../TDCSG/Continuation/HalfCertificateCount.lean).

**Equal signs.** A first radical difference must be even by reflection
and strictly smaller than two in magnitude. Thus the radical rows
agree. If $B(g)\ne0$, the trace table gives
$$
 B(gi)-B(g^5 i)=B(g)A(i).
$$
So the rational rows agree too. Product traces give a common orientation.
If the radical coordinate vanishes throughout a row, multiplicativity
puts it in the fourth or sixth roots with zero, handled by
[the integral theorem](../../TDCSG/Continuation/HalfCertificate.lean).

## Precision

[TwelfthGap.lean](../../TDCSG/Continuation/TwelfthGap.lean) proves `prime_gap`. The principal readings at levels one and
prime $p$ differ by $1/(2^p-1)$, since only multiples of $p$ are lost.
The [gap experiment](../../scripts/continuation/TwelfthGap.lean) enumerates twelfth-root
rows by extending along unit subgroups. It orders exact readings in
$\mathbb Q(\sqrt3)$ and skips zero gaps, combining repeated presentations
and conjugates. Minimality over arbitrary pairs in the table is experimental.
The [precision estimates](holonomy-reading-precision.md) prove the exact
minimum against the level-one reference for every level bound at least two.

| Level bound | Presentations | Distinct readings | Closest levels | Gap |
|---:|---:|---:|---:|---:|
| 8 | 22 | 16 | 7, 3 | $2/889$ |
| 16 | 72 | 44 | 13, 1 | $1/(2^{13}-1)$ |
| 32 | 180 | 96 | 31, 1 | $1/(2^{31}-1)$ |
| 64 | 532 | 255 | 61, 1 | $1/(2^{61}-1)$ |
| 128 | 1514 | 695 | 127, 1 | $1/(2^{127}-1)$ |
| 256 | 3936 | 1681 | 251, 1 | $1/(2^{251}-1)$ |

Replay with `lake build TDCSG.Continuation.TwelfthGap`, then
`lake env lean scripts/continuation/Twelfth.lean` and `lake env lean scripts/continuation/TwelfthGap.lean`.
The [full trace proof](holonomy-full-trace.md) projects higher-order
traces onto integer coordinates and uses this theorem for the small alphabet.
