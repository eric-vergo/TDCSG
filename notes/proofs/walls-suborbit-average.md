# Exact stabilizer averages on finite supports

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $H$ be a subgroup of permutations of a set $X$, and let $F$ be a
finite set of distinct sites. The restricted permutation matrix $K_g$
has entry $1$ at $(x,y)\in F\times F$ exactly when $gy=x$. There is a
finite list $g_1,\ldots,g_m$ in $H$, with $m>0$, for which
$$
\left(\frac{1}{m}\sum_{a=1}^m K_{g_a}\right)_{x,y}=
\begin{cases}
1/|Hy| & \text{if $Hy$ is finite and $x\in Hy$},\\
0 & \text{otherwise.}
\end{cases}
$$
The list depends on $F$. Lean uses `Set.ncard`, whose value on an infinite
set is zero, and the inverse of zero in $\mathbb C$ is zero.
[exists_uniform_orbit_average](../../TDCSG/Walls/SuborbitAverage.lean)

## Choosing the permutations

Form the tuple $u$ of sites of $F$ whose $H$-orbits are finite. Its joint
orbit $T$ lies in the product of these finite orbits, so $T$ is finite.
It contains $u$, including when the tuple is empty. Choose $t_v\in H$
with $t_vu=v$ for each $v\in T$.

For each site $y\in F$ with infinite orbit, each $v\in T$ and each target
$x\in F$, the condition $h(t_v y)=x$ either has no solutions or describes
one left coset of the stabilizer of $t_v y$. That stabilizer has infinite
index by orbit–stabilizer. The finite coset covering theorem then gives
one $h\in H$ outside all of these cosets. Use the uniform list $(ht_v)_{v\in T}$.
This gives a zero column on $F$ for each site with infinite orbit.

Left multiplication by $h$ permutes $T$. For a finite-orbit site $y$, the
coordinate projection from $T$ onto $Hy$ is equivariant and surjective.
For any two values in $Hy$, a group element sending one value to the
other induces a bijection of the fibers. Each fiber therefore contains
$|T|/|Hy|$ tuples. Uniform averaging gives the displayed entries.

## Stabilizers and code compression

Take $H=H_q=\{g\in G:gq=q\}$ for a site $q\in F$. Its orbit contributes
the singleton block at $q$ with coefficient one. Each other finite orbit
$O$ meeting $F$ contributes a block of ones on $(F\cap O)\times(F\cap O)$
with coefficient $1/|O|$. These blocks occupy disjoint sets of sites.
If every other site has at least $n>1$ distinct images under $H_q$, the
sum of the weights of blocks containing any such site is at most $1/n$.
The block matrix belongs to the span of the restricted $G$-permutation
matrices by the explicit average above.
[exists_average](../../TDCSG/Walls/SuborbitAverage.lean)

For a one-register code with orthonormal columns $C$, the errors here are
phase-free permutations, with no erased positions. The relative errors
range over $G$. The Knill–Laflamme condition says that $C^*K_gC$ is scalar
for every $g\in G$, so the stabilizer block matrix also has scalar
compression. This matrix equality applies to every pair of logical basis
vectors, including distinct ones. [KL](../../TDCSG/Walls/SuborbitBasic.lean)
