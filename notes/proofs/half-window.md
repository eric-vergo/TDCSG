# A finite half-turn window at unequal radii

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For orders $(2,n)$ with $n\ge5$ and centers $-1,1$, put $h_2=2\sin(2\pi/n)$.
Every orbit has at most $n(1+32n^2)$ points when the half-turn radius is at
most $h_2$, for every radius of the $n$-turn disk. The mixed group is finite
by the uniform orbit bound. For each $n$ there is an $H>h_2$ such that the
group is finite for every half-turn radius $h\le H$ and every other radius.
Both theorems allow real radii, with an empty disk when its radius is
negative. The mixed-radius setup and the fivefold starting point are in the
original paper.
[Hearn et al., *Two-Disk Compound Symmetry Groups*, pp. 30–32](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf)

## The closed window

Write $u=z+1$, $\zeta=e^{-2\pi i/n}$, and let $a$ be a power of $\zeta$.
A right rotation acts by $S_a(u)=2+a(u-2)$, and a half turn followed by a
right rotation acts by $T_a(u)=S_a(-u)$. If $h\le |1-a|$, the only possible
target of $S_a$ with both endpoints in $|u|\le h$ is $1-a$. Indeed, writing
$S_a(u)=(1-a)+d$ yields $au=d-(1-a)$. Both $|(1-a)+d|$ and $|(1-a)-d|$
are at most $|1-a|$, so the parallelogram law forces $d=0$. For
$h<|1-a|$, the only candidate target lies outside the disk. The chord identity

$$
  |1-\zeta^k|=2\sin(\pi k/n),\qquad 0\le k\le n
$$

therefore restricts nonzero powers with a non-tangent return to the two
nearest residues. The zero power is the identity for $S_a$, and for $T_a$
it is the half turn itself.

The product $T_{a^{-1}}T_a$ translates by $4(1-a^{-1})$. For $a=\zeta$ or
$a=\zeta^{-1}$ its length exceeds $2h$, since $h_2<2|1-\zeta|$. Repeated
returns with one fixed $a$ have period dividing $2n$, as their affine
factor is $-a\ne1$. To make the finite cover invariant, start such strings
at either sign of the initial right cycle or at either sign of any
tangency point. Include both signs of their endpoints, and require that
each string stays in the half-turn disk. A right turn from the endpoint
after a half turn can extend the string in the same direction. An opposite
turn is ruled out by the translation bound. A right turn without the
preceding half turn can retrace the previous right turn or combine with it
into a second power and reach a tangency. All other legal powers are
already covered by their tangency targets. Saturating by the right
rotation gives an invariant set for the two actual disk generators,
including points outside the half-turn disk.

The cover uses at most $4n$ starting points, two directions, $2n$ lengths,
and two endpoint signs. Add the initial seed, then take at most $n$ right
phases for each of these points. This gives $n(1+32n^2)$. At five the second
power has an actual rim-to-rim return, so dropping tangencies would omit
legal closed-disk transitions. The geometric lemmas and group bound are in
[HalfWindowGeometry.lean](../../TDCSG/CriticalRadius/HalfWindowGeometry.lean)
and [HalfWindow.lean](../../TDCSG/CriticalRadius/HalfWindow.lean).

## A strict uniform gap

Take a reference right disk of radius $h_2+3$, containing the half-turn
disk through $h_2+1$. At each seed in the reference right disk, the finite
orbit at $h_2$ has a positive minimum distance margin for points outside
the half-turn disk. For nearby seeds and sufficiently small enlargements of
the half-turn disk, any active half turn corresponds to an active half turn
on the old orbit. Every right turn on a perturbed point can be simulated on
the old orbit because that orbit stays in the reference right disk. The
difference between the perturbed position and its reference point is the
initial displacement multiplied by a $(2n)$-th root of unity. Each
neighborhood thus has a bound on orbit size that works for every right
radius. A finite subcover of the reference right disk gives one enlargement
and one bound. Every seed outside the reference right disk stays outside it
and has at most $n$ sites because only the right turn can act there.
[HalfWindowStability.lean](../../TDCSG/CriticalRadius/HalfWindowStability.lean)

## Comparison with the mixed first radius

For admissible equal orders, put $F=\operatorname{firstRadius}(n,n)$. The
projection in the mixed half-turn reduction implies that the least right
radius permitting infinitude for some half-turn radius is $2F$. The lift
at equal radii $2F$ attains that minimum and the common-radius threshold.
With the right radius fixed at $2F$, the finite window still reaches
strictly beyond $h_2$. At five one can keep the right radius fixed at
$2\sqrt{3+\varphi}$ and choose the smaller half-turn radius
$2\sqrt{2+\varphi}$ to make the orbit of $-1$ infinite.
[CapacitySynthesisMixed.lean](../../TDCSG/Tensor/CapacitySynthesisMixed.lean) ·
[HalfWindow.lean downstream checks](../../scripts/critical-radius/HalfWindow.lean)

The compactness proof gives no explicit lower bound for $H-h_2$. The
optimal half-turn radius and its algebraicity remain open, both at fixed
right radius and when optimizing over it.

The downstream script was checked through `import TDCSG` with warnings as
errors. The six public window declarations and the three named probes
report only `propext`, `Classical.choice`, and `Quot.sound`.
