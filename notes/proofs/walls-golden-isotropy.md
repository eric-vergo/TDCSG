# Six dense orbits with nontrivial affine returns at order ten

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Use closed disks centred at $-1,1$, with radius
$r\ge U_{10}=\sqrt{34-14\sqrt5}$. The active core $K_r$ consists of
the overlap and its images under powers of either single-centre turn.
For $p\in K_r$, consider reachable affine maps $z\mapsto p+u(z-p)$
fixing $p$. The slope $u$ determines the whole return map. Different
words may give the same map. A return at a rim contact uses the closed
test and need not describe the action on a neighbourhood.

Write $\eta=e^{i\pi/5}$, $\zeta=\eta^2$, $\varphi=(1+\sqrt5)/2$,
$t=(\eta-1)/(\eta+1)=i\tan(\pi/10)$,
$O=\mathbb Z[\eta]=\mathbb Z[\zeta]$, $G=2O$ and $v=p-1$.
The [classification](../../TDCSG/Walls/GoldenIsotropy.lean) gives the
following disjoint cases. For order $h$ the slopes are exactly the
solutions of $u^h=1$.

| Test | Order $h$ | Representatives, one per exceptional orbit |
| --- | ---: | --- |
| $v\in G$ | 10 | $\sqrt5-2$ |
| $v\in O\setminus G$ | 2 | $0,\ 2-\varphi,\ \varphi-1$ |
| $(1+\eta)v\in G$, $v\notin G$ | 5 | $t,\ 3t$ |
| All other active points | 1 | |

Each of the six exceptional orbits has closure $K_r$. All the
[representatives](walls-golden-isotropy-seeds.md) lie in the overlap
already at $U_{10}$. In the namespace
`TDCSG.Supercritical.GoldenIsotropy`, `six_orbits` gives the closures,
pairwise disjointness and exact return slopes. `ncard_returns` counts
the slopes on each exceptional orbit.

## Two return tests

The [exact frame theorem](supercritical-golden-frame.md) reduces a
return to $u^{10}=1$ and $(1-u)v\in G$. Two active points are in the
same orbit exactly when their offsets differ by multiplication by a
power of $\eta$ followed by addition of an element of $G$. For a fixed
offset the admissible slopes are closed under multiplication since
$1-uw=(1-u)+u(1-w)$ and powers of $\eta$ preserve $G$.

The half-turn test is $2v\in G$, or $v\in O$. The fifth-turn test is
$(1-\eta^2)v\in G$. Since $(1-\eta)(\eta^3+\eta)=1$, this is equivalent
to $(1+\eta)v\in G$. For any tenth root $u$, the decomposition
$u=(u^2)^3u^5$ separates these tests. If $u^2\ne1$, then $u^2$ generates
all fifth roots. If $u^5\ne1$, then $u^5$ is the half-turn. Thus each nonidentity
part requires exactly its corresponding test.
[Lean arithmetic](../../TDCSG/Walls/GoldenIsotropyBasic.lean)

## Classifying the residues

For an integer label $a=(a_0,\ldots,a_4)$ let
$P(a)=\sum a_j\zeta^j$ and $W(a)=\sum a_j$.
Then $P$ has image $O$ and kernel the constant labels. Indeed, any
cyclic shift of a zero projection still has zero projection and the
same weight, so injectivity of the pair $(W,P)$ forces shift invariance.
Conversely $1+\zeta+\cdots+\zeta^4=0$. Multiplication by
$\eta=-\zeta^3$ acts on labels by $(Ta)_j=-a_{j+2}$, with indices
taken modulo five.

**Half-turn.** Write $v=P(a)$. Reduction modulo $G$ records the five
parities up to simultaneous complementation, since all constant
labels project to zero. Rotating the offset allows any cyclic shift.
Complement to at most two odd entries. The four possibilities are
empty, a singleton, a pair separated by two indices and an adjacent
pair. These are the four real representatives in the table, in order.
Lean checks coverage of all 32 patterns and separation of the four
representatives by finite enumeration.

**Fifth-turn.** Write $(1+\eta)v=2P(a)$. Addition of $G$ to $v$
changes $P(a)$ by $(1+\eta)O$. The quotient is detected by $W(a)$
modulo five. Indeed $W(b+Tb)=0$ and a constant label changes weight
by a multiple of five. Conversely, subtract a constant to obtain a
label $c$ of weight zero. Then $c=b+Tb$ for
$$
 b=(0,c_1+c_3,-c_0,c_3,-c_0-c_2).
$$
Thus $W(a)\equiv0$ precisely when $v\in G$. Rotation negates the
residue, leaving two nonzero classes, represented by the weights
$-1,-3$ of the labels for $t,3t$. If the half-turn test also holds,
$2P(a)\in(1+\eta)O$, so $2W(a)\equiv0$ and $v\in G$. This proves
that the two lists meet exactly in the order-ten orbit.
[Lean residue tests](../../TDCSG/Walls/GoldenIsotropyResidues.lean)

## Strict paths and holomorphic germs

For $r>U_{10}$ put $E_r=\bigcup_{U_{10}\le s<r}K_s$. A strict
motion is a frame realized at some smaller radius. From $p\in E_r$
its endpoint $q$ belongs to $E_r$ because we can increase the smaller
radius to include the starting core. Conversely, for $p,q\in E_r$
choose a common smaller radius at which both are active. The frame
transfer theorem realizes every closed frame between them at that
smaller radius. Hence the strict orbit is the intersection of the
closed orbit with $E_r$, and all closed return slopes occur strictly.

Along a motion of slope $u$, Taylor coefficient $k$ in the local
coordinate at its endpoint is multiplied by $u^{-k}$. Comparing any
two paths with a common endpoint reduces to comparing a loop with
the empty path. Thus on each exceptional orbit, a germ is path
independent exactly when every nonzero Taylor coefficient has degree
divisible by $h$. One primitive return forces the condition, and
$u^h=1$ suffices for all loops. Every germ off these orbits in $E_r$
is path independent. See [strict motions and germs](../../TDCSG/Walls/GoldenIsotropyGerm.lean)
and the [Taylor transport law](../../TDCSG/Continuation/GermTaylor.lean).

## Radius two

For $p\in E_r$, smaller closed orbits are dense in each sufficiently
large earlier core. Their union therefore has closure containing
$E_r$. The open overlap is dense in the closed overlap and all its
single-centre rotations lie in $E_r$. Continuity of these rotations
gives $\overline{E_r}=K_r$, hence every strict orbit from $E_r$ has
closure $K_r$. All six representatives lie in $E_r$ for every
$r>U_{10}$. For $r>2$, $E_r$ fills the open union.

At $r=2$ the open union loses precisely its two centres when restricted
to $E_2$. For a point at distance $0<d<2$ from one centre, a nearest
power of its turn gives squared distance at most $4-2d+d^2<4$ from
the other. This puts the point in the strict orbit of an open overlap
point, hence in $E_2$. Both centres have singleton strict orbits because
each lies on the other rim. They still admit all ten return slopes by
turning about themselves, so their Taylor degrees must be multiples
of ten. This separates strict point density from affine returns.
The [endpoint theorems](../../TDCSG/Walls/GoldenIsotropyTwo.lean)
do not assert strict density at $U_{10}$.
