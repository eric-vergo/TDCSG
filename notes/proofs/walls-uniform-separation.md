# Separating limits by fixed-point tests

Eric Vergo and OpenAI GPT-6.3 Astra

[UniformSeparation](../../TDCSG/Walls/UniformSeparation.lean) works with two
families $x_i,q_i$ along a nontrivial filter. A fixed-point test asks whether
a specified disk permutation fixes a point. The condition `EventuallySync` is

$$
\forall g\in G_r,\quad
\text{eventually }\big(g(x_i)=x_i\iff g(q_i)=q_i\big).
$$

The set of indices where the answers agree can depend on $g$. Conjugating
the test by a fixed permutation transports this condition to the transformed
pair. In any fixed finite word, the two paths therefore eventually agree
at every step about whether that step moves them. A step fixing both keeps
their distance unchanged. A step moving both acts on them by the same
global rotation, again preserving their distance. This proves
`EventuallySync.dist_eq`.

## A word with strict slack

Write $D$ for the closed disk union at radius $r\ge S$, where $S$ is the
fivefold necklace radius. Suppose $z$ lies in an open disk and $y\in D$
differs from $z$. At $r=S$ also require $z$ to avoid the eight necklace
points. Then `exists_strict_separator` gives a word valid at $z$ already
at some smaller radius $t<r$, whose unrestricted rotation product sends
$y$ outside $D$.

To see this, put $d=y-z$ and maximize
$\operatorname{Re}(p\overline d)$ on $D$. At a maximizer, $p+d$ lies
outside $D$ since the functional increases by $|d|^2$. This remains true
in a neighborhood of $p$, which meets the open disk union.
[Dense translations](../../TDCSG/Walls/FoldStabilizer.lean) give a pure
translation sending $z$ into this open intersection while avoiding the
finite necklace. Its image of $y$ lies outside $D$. The
[strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean)
realizes the same global map by a word valid at $z$ with slack.

## Passing to the limit

Suppose $x_i\to z$ with $x_i\ne z$ eventually, and $q_i\to y$ with
$q_i\in D$ eventually. Under the same interior and necklace hypotheses on
$z$, `EventuallySync.limit_eq` forces $z=y$.

Indeed, for a separating word, at each prefix the first trajectory
eventually lies inside the next disk by strict slack. It also eventually
avoids the rotation centre. This follows by convergence if the limiting
prefix image differs from that centre, and by injectivity of the prefix
rotations and $x_i\ne z$ if it equals the centre. Thus the next step moves
the first point. The matching test forces it to move the second point too,
so that step acts by the unrestricted rotation on both. Induction gives
convergence of the second trajectory to the unrestricted image of $y$.
Actual disk permutations preserve $D$, whose closedness now contradicts
the escape of this image.

The argument uses continuity of the unrestricted rotations only.
Disk permutations may be discontinuous at the boundaries. A first
trajectory eventually equal to its limit requires a separate argument.

## Further question

For general admissible equal orders $n,n$ and $r>\operatorname{superRadius}(n,n)$,
can the same finite-test argument use `strict_of_supercritical_endpoints`
with no exceptional seeds? One step to check is whether the unrestricted
group has a dense family of pure translations for each such order.
