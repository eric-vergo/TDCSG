# Separating a site whose orbit closure has interior

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For equal order $n>1$, suppose the closure of the orbit of $p$ has
nonempty interior. For **every** $q\ne p$ in the plane there are a disk
word $g$ and a centre $c$ such that
$$0<|g(p)-c|\le r<|g(q)-c|.$$
[PairCone](../../TDCSG/Walls/PairCone.lean) proves this as
`exists_separating_test_of_interior`. The same test distinguishes the
signatures and conjugates a generator into a full $n$-cycle at $p$
fixing $q$. The signature result needs only $n\ne0$.

No strict-orbit condition at either centre enters. In particular the
[large-order density theorem](../../TDCSG/Supercritical/LargeOverlap.lean)
gives separation already at radius two for equal orders at least 110.

## Tracing the pair

Suppose instead that whenever the first site lies in a tested closed
disk away from its centre, the second lies in that disk too.
Trace the two sites as $x,x+v$ through signed turns with both inputs
in the disk of each turn. All first-orbit points occur as first
endpoints of traces. Indeed, follow a word for the desired point,
omitting each letter fixing the current first site. The retained
letters move that site, so the assumption puts its current companion
in the same disk. The companion's final position can depend on the
trimmed word.

Along any trace, the displacement $v$ changes only by multiplication
by $n$th roots of unity. Thus $v^n=(q-p)^n$ and $v\ne0$. Write $F_v$
for first endpoints with fixed displacement $v$. There are only
finitely many such sets, all bounded.

## A forbidden shift

Use the [chord cone](../../TDCSG/Walls/BlockCone.lean) of shifts
$\delta$ satisfying, for some $0<t<1/2$,
$$4(|r|+1)|\delta-tv|<t|v|^2,$$
with $|\delta|<|v|-r$ also required if $|v|>r$. Write
$\delta=av$. This condition persists under simultaneous rotation
of $v$ and $\delta$.

Suppose the pair $x,x+v$ makes an active step about $c$ and the
shifted pair is also traced. Strict convexity with the indicated
error margin places $x+\delta$ strictly inside the disk. Unless
$x+\delta=c$, the hypothesis puts its companion in the disk too.
In the centre case $|v|\le r$ suffices. If $|v|>r$, then
$|v|\le |x+v-c|+|\delta|<r+(|v|-r)$, impossible.
Thus the shifted pair can follow the turn. Applying the same argument
to the inverse turn proves the equivalence
$$x+av\in F_v\quad\Longleftrightarrow\quad
p+a(q-p)\in F_{q-p}$$
along every trace ending at $x,x+v$. Consequently a single pair
$x,x+\delta\in F_v$ with cone shift $\delta$ gives
$F_v+\delta\subseteq F_v$. Boundedness forces $\delta=0$.

## From one displacement to the full orbit

If the closure of $F_v$ contained an open ball, choose $x\in F_v$
inside that ball and choose $t>0$ small enough to keep $x+tv$
inside it with the shortness condition strict. Nearby points give
nonzero cone shifts, so density in the ball produces the forbidden
second point of $F_v$. Each closure therefore has empty interior.
Their finite union cannot contain an open set, a contradiction.

The next question for a fixed orbit is whether one can control the
length of this separating word. Nonempty interior alone gives no
length bound in this proof.
