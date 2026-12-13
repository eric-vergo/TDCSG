# Compressing bounded transverse covers

Authors Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

The target is `smallDifferenceRadii n = boundedCosetRadii n` for nonzero
order $n$. The stronger construction starts with an infinite-range
normalized switch walk at radius $r$ with a finite coset cover, bounded
auxiliary offsets, and an integer height proper jointly with the physical
and auxiliary coordinates. It seeks an injective switch walk at the same
radius with a finite coset cover by a subgroup whose height is proper in
the plane. The construction may choose a new phase and a new walk.

A small difference witness gives the initial walk by
`exists_infinite_switch_walk_of_small_difference_prefixes`. In the reverse
direction, `exists_infinite_switch_walk_of_bounded_coset_prefixes` and
`mem_smallDifferenceRadii_of_infinite_switch_walk_with_finite_coset_cover`
give small difference bounds from a bounded coset witness.

## A common set of sources

Let $H$ be the initial subgroup, $h$ its height, $w:H\to\mathbb R^k$ the
auxiliary homomorphism, and $B$ the bound on auxiliary offsets. The
infinite range forces $r>0$. Choose $t>0$ with $tB\le r$ and work in
$E=\mathbb C\times\mathbb R^k$ with its maximum norm. Lift offsets by
$F(z)=(z,tw(z))$ and representatives by $e(b)=(b,0)$. Use
`CosetWalk.stripGraphOf` with these lifts. The walk is active at
$p_0=(p,0)$, and joint properness still holds after scaling. Choose the
sign of $h$ so the starting vertex reaches unbounded positive heights.

By `exists_submodule_of_small_norm`, a real subspace $W\subseteq E$
contains every $F(z)$ with $\|F(z)\|<\delta$ for some $\delta>0$, and the
image of $F$ in $W$ is dense in $W$. The offset lifts of the original
walk form a bounded set because there are finitely many representatives.
For any $\eta>0$, cover those lifts by finitely many balls of radius
$\eta/2$. One ball contains offsets of unbounded positive height. Taking
differences with a fixed offset from that ball gives $g\in H$ with
$\|F(g)\|<\eta$ and arbitrarily large $h(g)$. Taking $\eta\le\delta$
places these differences in $W$.

Each phase in $p_0+W$ has a source for every target at least the graph's
step bound. To see this, take a neighbourhood in which sources are
subsets of those at the desired phase. Approximate the displacement from
that phase back to $p_0$ by an offset lift in $W$. Add a tiny lift of
large enough positive height that the translation crosses above the
original starting vertex. Take a path from that vertex to the target
plus the rise of the translation. Apply
`StripGraph.Translation.exists_prefix_to_source` to obtain a source at
the translated phase in the chosen neighbourhood. Membership transfers
to the desired phase by `StripGraph.eventually_sources_subset`.

Apply `StripGraph.exists_eventually_sources_eq_of_continuous` to the
continuous family $y\mapsto p_0+y$ on $W$. This gives $y\in W$,
$\varepsilon>0$, a target $L$ at least the step bound, and a nonempty
finite source set $S$. For all phases in the $W$-ball of radius
$2\varepsilon$ about $q=p_0+y$, the set of sources is $S$ at every target
at least $L$.

## Paths for small shifts

Suppose $F(g)\in W$, $\|F(g)\|<\varepsilon$, and $h(g)$ is at least the
step bound. For any $Z\in W$ with $\|Z\|<\varepsilon$, the phases
$x=q-Z$ and $x-F(g)$ both have source set $S$. For each $u\in S$, take a
path from $u$ at $x$ to height at least $L+h(g)$. The bounded source
witness from `StripGraph.mem_sources_iff_exists_bounded_path` keeps
this path between heights zero and $L+h(g)+\mathrm{step}$. Since the
source starts strictly below $h(g)$, the last entrance across that
height yields a prefix ending at the translate by $g$ of a source
$u'\in S$ at $x-F(g)$.

For any fixed finite list of shifts, all these paths use a finite pool
of lifted vertices. Their heights have a common bound and their lifted
centres have distance at most $r+\varepsilon$ from $q$. Use
`StripGraph.finite_vertices` and let $A'$ be the finite set of physical
centres of the pool, including the sources. Project a prefix to the
plane and translate each centre by $z=Z.1$, retaining its physical disk
label. Every state is active at $q.1$ and every edge satisfies the
switch equation because the centre differences are preserved. The path
starts at $z+\operatorname{center}(u)$ and ends at
$z+g+\operatorname{center}(u')$, using centres in $z+A'$. For any later
path, the same argument uses whichever small lift of the new cumulative
displacement is convenient.

## Choosing shifts with a proper planar height

Consider offsets of height at least the step bound and lifted norm
less than $\min(\varepsilon,\delta)/10$. If two of their physical
projections are nonparallel, choose such offsets $v,w$ and let
$V=-2v$, $W_0=-2w$. Choose an offset $u$ with a sufficiently small lift
and $h(u)\ge h(v)+h(w)+\mathrm{step}$. Set $d=-v-w+u$. Its height is at
least the step bound and its lift has norm less than $\varepsilon$.
The coefficients of $d$ in the basis $V,W_0$ lie in $(1/4,3/4)$ for
small enough $u$, by continuity of the linear coordinate functions
at $-v-w$. For $k>0$, any equality $kd=iV+jW_0$ with integers $i,j$
would force $i,j>0$. Applying $h$ would equate a positive height with a
negative one.

If all those physical projections are collinear, fix one nonzero $v$
among them, set $V=-2v$, and take $W_0=0$. Choose $u$ with a sufficiently
small lift and $h(u)\ge h(v)+\mathrm{step}$ from the same family.
Then $d=-v+u$ has a coefficient in $(1/4,3/4)$ along $V$, height at
least the step bound, and lift of norm less than $\varepsilon$. As
before $kd=iV$ with $k>0$ would force $i>0$ and contradict the signs of
the heights. For constructing the new subgroup only, use $Iv$ as the
second side. An integer relation between $kd$, $V$, and $Iv$ has zero
coefficient on $Iv$ because $d$ and $V$ lie on the real line of $v$.

In both cases, `exists_addSubgroup_with_proper_height` gives a subgroup
$H'$ with an integer height proper jointly with the physical norm,
containing the shifts $-V$, $-W_0$, and $d$. The nonzero shifts on this
list have small lifts in $W$ and sufficiently large positive height
in the original subgroup. The zero shift can use a trivial path.

## Building an infinite walk in the plane

Fix one source in $S$ as the start. Work in the normalized switch graph
at phase $q.1$ and radius $r$, restricted to centres in $H'+A'$. Let
$P\subseteq H'$ contain the displacements $z$ for which a state at
$z+\operatorname{center}(u)$ with the label of some $u\in S$ is
reachable from the start. This set contains zero.

If $z=aV+bW_0$ belongs to $P$ with $a,b\in[0,2]$, take
$Z=aF(V)+bF(W_0)\in W$. The bound on the two side lifts gives
$\|Z\|<\varepsilon$. Use the projected paths to show that
$z-V$, $z-W_0$, and $z+d$ belong to $P$. The coefficient lemma asks
for these closures at $[0,2]^2$ and shows $P$ is infinite. In the
iteration, add $d$ at coefficients in $[0,1]^2$, then subtract a side
if its coefficient exceeds one. This represents every nonnegative
multiple of $d$ modulo the integer span of the sides by an element
of $P$. Distinct multiples have distinct representatives.

Because $S$ is finite, any finite set of reachable states could witness
only finitely many displacements in $P$. There are therefore infinitely
many reachable states. The graph is finitely branching since there are
two labels and the exponent of a switch can be reduced modulo $n$.
Apply `SwitchWalk.exists_injective_walk` to obtain an injective walk
in the restricted graph. Its range of physical centres is infinite,
each centre belongs to $H'+A'$, and every state is active at the
original radius $r$. Apply
`mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover`
to complete the proposed inclusion.
