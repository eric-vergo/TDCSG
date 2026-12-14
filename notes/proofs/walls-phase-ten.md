# Cycling one site while fixing another

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $D$ be the union of the closed radius-$r$ disks about $-1,1$ and
$L$ their intersection. Write $s_c$ for the clockwise turn of angle
$2\pi/n$ about $c$ on its closed disk, fixing the exterior. The two
turns generate a permutation group $G$ of the plane. The stabilizer
$H_q=\{g\in G:gq=q\}$ acts on the other sites.

**Theorem.** In each row take $p\ne q$. There is a word $h\in G$ and
a centre $c$ such that $g=h^{-1}s_c h$ fixes $q$ and the $n$ points
$p,gp,\ldots,g^{n-1}p$ are distinct.

| Order and radius | Allowed $p$ | Allowed $q$ | Lean theorem |
| --- | --- | --- | --- |
| Admissible equal orders, $r>T_n$ | $D$ | $D$ | [exists_conjugate_cycle_of_superRadius_lt](../../TDCSG/Walls/PhaseSeparationThreshold.lean) |
| Five, $r\ge T_5$ | $D$ | $D$ | [exists_conjugate_cycle_five](../../TDCSG/Walls/PhaseSeparationThreshold.lean) |
| Seven, $r\ge T_7$ | $D$ | $D$ | [exists_conjugate_cycle_seven](../../TDCSG/Walls/PhaseSeparationThreshold.lean) |
| Ten, $r\ge U_{10}$ | Active core | $\mathbb C$ | [exists_conjugate_cycle_ten](../../TDCSG/Walls/PhaseSeparationTen.lean) |
| Ten, $r\ge 2$ | $D$ | $\mathbb C$ | [exists_conjugate_cycle_ten_of_two_le](../../TDCSG/Walls/PhaseSeparationTen.lean) |

Here $T_n$ is the threshold for infinite orbits throughout $D$.
At ten the corresponding [overlap threshold](../../TDCSG/Supercritical/TenCoverExact.lean)
is $U_{10}=\sqrt{34-14\sqrt5}<2=T_{10}$. The
[active core](../../TDCSG/Supercritical/ActiveCore.lean) consists of the
sites whose orbit meets $L$. It is the union of the rotations of $L$
about either centre by integral multiples of $2\pi/n$. At ten it equals
$D$ for $r\ge2$. Below two the hypothesis on the moving site matters.
Both centres are fixed by both generators in that range.

## From a separating turn to a cycle

For a turn moving $hp$, the point $hp$ belongs to its disk and differs
from $c$. Its distance from $c$ is preserved, so the whole cycle uses
the same disk. With $\zeta=\exp(-2\pi i/n)$,
$$
h g^j p = s_c^j(hp)= c+\zeta^j(hp-c).
$$
The multiplier $\zeta$ has order $n$. Distinct powers in the indicated
range give distinct images under $h$, hence distinct sites. This is
[IsConjugateTurn.injective_pow](../../TDCSG/Walls/PhaseSeparation.lean).
The images under $h$ form a regular polygon. The permutation $h^{-1}$
can act by different isometries on different vertices.

## Transferring the disk tests

Suppose every conjugated generator fixing $q$ fixes $p$. Applying the
same word $w$ to both sites preserves this implication because
$w^{-1}(h^{-1}s_c h)w=(hw)^{-1}s_c(hw)$. It applies in particular to
each generator at the current pair $x,y$.

Follow any word for which each turn finds the current first point in
its closed disk. If $x\ne c$, the turn moves $x$, hence moves $y$ and
acts by the same rotation at both. If $x=c$, then $y$ either rotates
about $x$ or stays put. Thus the distance between the two sites remains
$d=|q-p|$ in every case.

To replay the same affine maps at both sites it suffices that $d\le r$
whenever a centre is reachable from $p$. If the orbit avoids the centres,
there is nothing to check. If the orbit is dense in $D$, follow active
words to points arbitrarily close to the left centre but distinct from
it. Such words exist because deleting the inactive turns of a path to
a given point preserves its endpoint at the first site. At each such
nearby endpoint the companion must lie in the left disk, so $d\le r$
by the triangle inequality. This also settles the **final** disk test
if an endpoint equals a centre.

Consequently, for a word active throughout at $p$ with affine map
$z\mapsto uz+b$, the endpoint at $q$ is $uq+b$. Their difference is
$u(q-p)$. In particular, for $u=1$ this difference always equals
$v=q-p$. We use two ways of obtaining many such translations.

1. When the orbit of $p$ and the strict orbit of the left centre are
   dense in $D$, [prescribing the multiplier](walls-phase-separation.md)
   gives translation endpoints dense in $D$. For $q\in D$ their
   companions are also in $D$ by invariance. This gives
   $D+v\subseteq D$ and applies in the first three rows.
2. Suppose translation endpoints **landing in** $L$ are dense there,
   and the first orbit is dense in $D$ or avoids the centres. At either
   final disk test the companion must lie in that disk too. Hence
   $L+v\subseteq L$, with no initial restriction on $q$. This is
   [exists_conjugate_cycle_of_overlap](../../TDCSG/Walls/PhaseSeparation.lean).

In either argument only the translation $x\mapsto x+v$ needs continuity
when passing to the closure. The disk permutations may jump across
the rims. For the resulting nonempty compact set $K$, maximize
$\operatorname{Re}(x\overline v)$ over $K$. At a maximizer, replacing
$x$ by $x+v\in K$ increases the expression by $|v|^2$, so $v=0$.
This contradicts $p\ne q$.

## Why the overlap argument reaches the tenfold endpoint

At $r=2$ the strict orbit of the left centre is a singleton. Instead
use the [tenfold frame criterion](../../TDCSG/Supercritical/GoldenFrame.lean).
Write $\eta=\exp(i\pi/5)$, so the clockwise disk multiplier at ten is
$\eta^9$. Let $\Lambda=2\mathbb Z[\eta]$, the additive group generated
by the steps $2\eta^j$. For $r\ge U_{10}$ and active $p$, an affine
map $z\mapsto uz+b$ is reachable by active turns exactly when
$up+b$ is active, $u$ is a power of $\eta$, and $b+u-1\in\Lambda$.
In particular each $x\in L\cap(p+\Lambda)$ is a translation endpoint
with $u=1$ and $b=x-p$.

Each coset is dense in the plane. Given a target, choose an auxiliary
ball about zero of radius at least $2\sqrt{4-\sqrt5}$ containing $p$
and containing the target in its interior. The predicate
$x-p\in\Lambda$ holds at $p$ and survives all legal short steps.
The [short-step density lemma](../../TDCSG/Supercritical/GoldenDeflationSteps.lean)
puts the target in the closure of the coset. This auxiliary radius
does not change the physical disk radius. Intersect the dense coset
with the open overlap and take the closure. Since $r>1$, this recovers
all of $L$, including its rim. See
[dense_overlap_translations_ten](../../TDCSG/Walls/PhaseSeparationTen.lean).

Below two, neither centre is in the active core, which is invariant.
From two onward [active-core density](../../TDCSG/Supercritical/GoldenOrbit.lean)
gives density in $D$. This verifies both alternatives needed for the
overlap argument in their respective ranges.

## One register and the remaining question

Use orthogonal states labelled by exact sites. Each error permutes
these sites by one unknown disk word, without additional phases or
erasures. For a fixed point alphabet $P$ with at least two symbols
and one active site at $r\ge U_{10}$, the identity and one other
permutation already violate the Knill–Laflamme equations. For distinct
labels choose a conjugated turn moving the active one and fixing the
other. The diagonal overlaps with the identity error are then zero
and one, whereas the equations require a single scalar. Repeated labels
fail the off-diagonal equation even for the identity.
[exists_not_kl_ten and the word-ball corollaries](../../TDCSG/Walls/PhaseSeparationTen.lean)
give a finite failing budget for each such alphabet. A
[budget fixed first](../../TDCSG/Walls/FiniteErrors.lean) still allows
arbitrarily large finite alphabets.

The cycle gives $|H_q p|\ge n$. Whether these orbits are
[infinite](walls-next.md#8-can-a-stabilizer-move-every-other-point-infinitely-often)
remains open. To see the distinction, consider the commutant, the
bounded operators $B$ on the square-summable site basis commuting
with all the permutation errors. The column $B e_q$ is constant on
each $H_q$ orbit. Thus $n|B_{pq}|^2\le\|B e_q\|^2-|B_{qq}|^2$
for the pairs above. An infinite orbit would force $B_{pq}=0$.
This operator observation is a written consequence. The Lean code
obstruction concerns point labels. For
[superposed logical basis states](walls-next.md#9-can-superposed-codewords-evade-the-point-obstruction)
the code projection need not commute with the errors, and the point
test alone does not settle exact recovery.
