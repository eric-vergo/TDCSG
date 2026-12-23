# Which fivefold orbits fail to repeat?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the closed fivefold action about $-1,1$ at $r>R=\sqrt{3+\varphi}$.
Write $T(x)$ for the first radius with an infinite orbit from $x$
and $\zeta=\zeta_5=e^{2\pi i/5}$.
Among all seeds with $T(x)\le r$, **only finitely many physical orbits
have a nonrepetitive internal chart**. There are also only finitely
many such charts up to translation. At four both counts are one.

## Recognizing the orbit from occupied sites

[StarExceptionalOrbit](../../TDCSG/Walls/StarExceptionalOrbit.lean)
proves `finite_exceptionalOrbits`, `finite_exceptionalClasses` and
`exists_orbitMarker_menu`. At each such radius a finite list of positive
patterns detects exactly the nonrepetitive charts. One occurrence of any
listed pattern determines the entire translated chart and its physical
orbit (`OrbitMarker.decode`). Its translation within the chart is unique.

Indeed a [failed chart](walls-star-exception.md) supplies a finite
weight-zero pattern first fitting at $r$. With $P,I$ the two projections,
the physical base $p$ must satisfy $T(p+2P(a))\le r$ for each requested
label $a$. There are finitely many possible bases. Keep the intended
one and add a strictly occupied label ruling out each alternative by
[one-sided separation](walls-orbit-row.md). The resulting pattern of
sites $I(a)$ fixes the base. Two occurrences recenter their charts on
that same base. One pattern per translation class suffices.

## Why only finitely many?

[Contact bounds](../../TDCSG/Walls/StarExceptionalOrbitContacts.lean)
use a finite family of prefix tests at a cutoff between $R$ and $r$.
Every minimizing base has two distinct pulled centres on its circle.
For a fixed pattern there are finitely many centres, hence finitely many
circle intersections (`finite_minimizers`).

Even across all patterns, each centre has form $-1+2P(b)$ with weight
zero or one. Orient their difference $2P(a)$ so $a$ also has weight
zero or one. The contact vectors $z,z-2P(a)$ lie in $\mathbb Q(\zeta_5)$
and have norm $r$. Their images under $\zeta_5\mapsto\zeta_5^2$ have
one common norm $s$ determined by $r^2$. Thus
$$
0<|P(a)|\le r,\qquad |I(a)|\le s,\qquad 1\le rs.
$$
The two bounds leave finitely many labels. Each gives at most two
vectors $z$. Modulo weight-zero translations, the base is $z-1$ or
$z+1$ (`minimizing_offset`). For the two projections compare
[Baake et al., Definition 6](https://arxiv.org/pdf/math/0609393#page=14).
Here the closed window retains boundary contacts.

The [controls](../../scripts/walls/StarExceptionalOrbit.lean) prove a dense
algebraic family with no exceptions. For $r=\varphi^k/n$, $k\ge0$ and
integer $n\ge2$, the product is $1/n^2$. In any interval $(a,b)$ above
$R$, take $\varphi^k>\max(b,ab/(b-a))$ and $n=\lfloor\varphi^k/b\rfloor+1$
(`golden_fraction_between`).

## The exact count at four

Here $s=4$. Parseval gives $\sum a_j^2\le13$. Put $U=|P(a)|^2$.
Dividing $(z-P(a))\overline{P(a)}$ by
$\zeta_5-\overline{\zeta_5}$ gives a real field element, so
$U(16-U)/(2+\varphi)$ is a square in $\mathbb Q(\sqrt5)$.
With $N$ its quadratic field norm, $5N(U)N(16-U)$ must be an integer
square. The [kernel-checked sieve](../../TDCSG/Walls/StarExceptionalOrbitFourArithmetic.lean)
checks two weights and four coordinates in $[-3,3]$, with the last
coordinate fixed by weight. The surviving half-chords have form
$2(\zeta^i-\zeta^j)$ or $-2(\zeta^i+\zeta^j)$. Thus $z=\pm4\zeta^i$.

[StarExceptionalOrbitFour](../../TDCSG/Walls/StarExceptionalOrbitFour.lean)
reduces the base to $\pm3$ or $\pm5$. At $\pm3$ all contacts have a
common strict shift. The two tips lie in one orbit. For **every** chart
index, failure is equivalent to membership of the seed in the orbit of
five and also to seeing an ordered pair $t,t-5$
(`Four.not_repetitive_iff_orbit` and `Four.not_repetitive_iff_pair`).

Run `lake env lean scripts/walls/StarExceptionalOrbit.lean`. The proved bound
on marker size is for a fixed radius. A [triangle](walls-star-triangle.md) can be
necessary elsewhere. A single bound across radii and bounds for choosing
sites from a prescribed pattern remain open.
