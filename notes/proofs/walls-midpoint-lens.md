# Exact fivefold lens prices

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $R=\sqrt{3+\varphi}$ and let $T(c)$ be the least radius with an
infinite closed orbit from $c$. The fivefold cyclotomic window of
unscaled radius $B>0$ at scale $h=\mathrm{chordScale}(k)$ has minimum
activation radius $T(c)+B|h|$ for every seed $c$. Each cyclotomic
difference $d\in\mathbb Z[\zeta]$ has a single word for the global
translation by $hd$, valid at all $c+hp$ with $|p|,|p+d|\le B$.
See `isLeast_cyclotomicWindow_all`. [Lean statement and proof](../../TDCSG/Walls/MidpointLens.lean)

The geometric result also applies to every represented affine map $g$.
Assume $T(x)=T(y)=R$ and $\rho>0$. One spelling of $g$ is valid at
$R+\rho$ throughout $\{z:|z-x|,|g(z)-y|\le\rho\}$ if and only if
$g(x)\ne y$ or $g$ has an active spelling at $x$ at $R$.
See `word_on_criticalLens_iff`. [Lean statement and proof](../../TDCSG/Walls/MidpointLensGlobal.lean)

## Common centre walks

The infinite critical orbit gives walks of arbitrarily large internal
diameter. Otherwise the two projection bounds give only finitely many
reachable labels, and each label has finitely many output frames.
Cross a long walk for $x$ at $R$ with a transverse strip for a nearby
$m$ at $t>R$. The crossing gives two labels of internal distance at
most one. Promoting their tests to one common window lets the existing
Parseval estimate certify equality or a basis edge. The edge's label
relation then holds in every window containing its two tests.
[Mixed-centre crossing](../../TDCSG/Walls/MidpointLensWalk.lean)

Every edge is implemented by a turn about the departing centre and an
inverse turn about the arriving centre. The angle is determined by
the basis direction of the edge. Concatenation gives a single
translation word on the entire family of windows carrying the walk.
A weight-zero endpoint $a$ acts as $z\mapsto z-2P(a)$, where $P$ is
the physical projection. [Common word construction](../../TDCSG/Walls/MidpointLensWord.lean)

## From small mismatch to the full lens

When $0<|g(x)-y|<1/5$, the parallelogram identity gives a uniform
positive margin about the midpoint $m$ of $x$ and $g^{-1}(y)$.
All the lens seeds have room at radius $R+\rho$ for the tests at $x$
at radius $R$ and at $m$ at a slightly larger radius $t$.
The common walks move $m$ and $g(m)$ close to zero. A representative
of the prescribed motion between those descended frames fits at the
remaining radius. The original word follows the first walk, that
representative, and the reversal of the second walk.
[Small affine lens](../../TDCSG/Walls/MidpointLensAffine.lean)

For translations, split a displacement in the ratios
$\varphi-1$ and $2-\varphi$. Both shorter displacements are cyclotomic
and fit along the segment between the original endpoints. Iteration
makes every step small. For arbitrary affine mismatch $a=g(x)-y$,
choose a point strictly between $a$ and zero and close enough to $a$
that the residual is small. The midpoint margin and convexity spare
uniform room to approximate that point by a cyclotomic translation.
Subtract this translation from $g$, apply the small affine lens
theorem, and then apply the translation within the target disk.
When $g(x)=y$, the lens is the whole source disk and shrinking the
radius by $\rho$ recovers exactly the active-word test at $x$.
[Translation subdivision](../../TDCSG/Walls/MidpointLens.lean)
[Arbitrary affine lenses](../../TDCSG/Walls/MidpointLensGlobal.lean)

The critical chord and cyclotomic coordinates use the geometry in
Theorem 2 of Hearn et al. and the physical and internal projections
of §3.2 of Baake et al. The common-window tests and word lifts are
verified directly in Lean. [Two-Disk Compound Symmetry Groups](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=4)
[Discrete Tomography of Planar Model Sets](https://arxiv.org/pdf/math/0609393#page=9)

## Checks and open questions

Run `lake build +TDCSG.Walls.MidpointLensGlobal` and
`lake env lean scripts/walls/MidpointLens.lean`. The script checks one
nonidentity word at two boundary-touching lens seeds at every
deflation scale, the aligned-ball criterion, and a lens with mismatch
larger than $1/5$. The axiom checks report only `propext`,
`Classical.choice` and `Quot.sound`. [Downstream checks](../../scripts/walls/MidpointLens.lean)

The aligned case leaves the question of critical affine attainment
for all represented pairs at the critical radius itself. The proofs
give finite words by existence, with no numerical word-length bounds.
The crossing width and the geometric slack provide quantities to
bound when studying shortest words as the mismatch tends to zero.
