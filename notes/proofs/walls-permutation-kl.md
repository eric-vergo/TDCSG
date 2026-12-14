# Infinite stabilizer orbits rule out a phase-free qubit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take any group $G$ of permutations of sites $X$. On one register
$\ell^2(X)$ with counting measure, the unknown error is
$U_g|x\rangle=|gx\rangle$. There is no site phase, erasure, extra input
register or flag revealing the word. Each logical basis vector $C_i$
is an arbitrary square-summable column vanishing outside a prescribed
set $A$. Images may leave $A$.

**Theorem.** Suppose that for each $q\in A$ and $p\in A\setminus\{q\}$
the set $\{gp:g\in G,\ gq=q\}$ is infinite. No family of two or more
orthonormal columns satisfies the exact Knill–Laflamme equations.
[PermutationKL.not_kl_of_infinite_suborbits](../../TDCSG/Walls/PermutationKL.lean)

At order ten on the closed union, the
[infinite stabilizer orbit theorem](walls-pair-infinite.md)
gives this obstruction for every $r\ge40$, including equality.
For $0<r<2$ a single code can have continuum many labels.
The argument leaves $2\le r<40$ open for arbitrary superpositions.
The [point-label obstruction](walls-phase-ten.md) already applies at two.
[Disk application](../../TDCSG/Walls/PermutationKLDisk.lean)

At every admissible equal order, let $T$ be the universal infinitude
radius of the closed union. The obstruction holds for
$r\ge100(\lceil4(T+10)\rceil+1)$, with $47{,}700$ sufficient
independently of the order. For $n\ge8$, $T=2$ and the formula gives
$4900$. Below $T$, a common-syndrome ball gives a code for every
alphabet embedding into the plane when $r>0$. The
arbitrary-superposition threshold near $T$ remains open.
[General equal-order application](walls-pair-general.md) ·
[Radius-$4900$ obstruction](../../TDCSG/Walls/HeightConsequences.lean)

## Isolating a single site by permutations

Fix $q$ and assume the infinite-orbit hypothesis just at $q$. Let
$H=\{g\in G:gq=q\}$. For each finite set $F\subseteq X$, choose
$g_F\in H$ sending every $p\in A\cap F$ other than $q$ outside $F$.
Indeed each forbidden equation $gp=y$ for $y\in F$ cuts out either
nothing or a left coset of the stabilizer of $p$ in $H$. Its index
is infinite. The [finite coset argument](walls-suborbit-average.md)
excludes a cover of $H$ by these sets.

Write $v_F,w_F$ for restrictions to $F$, extended by zero.
For $w$ supported on $A$, any $v$ and $q\in F$, we get exactly
$$
\langle v_F,U_{g_F}w_F\rangle=\overline{v(q)}w(q).
$$
The error made by truncation in the full inner product is bounded by
$$
\|v-v_F\|\,\|w\|+\|v_F\|\,\|w-w_F\|.
$$
This tends to zero as $F$ increases by inclusion through all finite
subsets. The same choice of permutations works for every pair of
vectors. This is convergence of matrix entries, with no assertion
of convergence in operator norm.

## The logical equations

The inverse permutation gives the inverse unitary, so relative
errors $U_g^*U_h=U_{g^{-1}h}$ run through the same family. The
[exact equations](../../TDCSG/Walls/PermutationKL.lean) require
orthonormal columns and, for every $g$, a single $z_g$ such that
$\langle C_i,U_g C_j\rangle=z_g\langle C_i,C_j\rangle$ for all
$i,j$. Use any column $k$ to evaluate $z_g$. The limit above yields
$$
\overline{C_i(q)}C_j(q)=|C_k(q)|^2\langle C_i,C_j\rangle .
$$
Two distinct columns have equal squared modulus and zero cross
product at $q$. Both vanish there. If this holds at every allowed
site, normalization is impossible.

For distinct point kets the [same equations](../../TDCSG/Walls/PermutationKLDisk.lean)
are equivalent to the [common syndrome rule](walls-syndrome-ball.md).
The matrix entry for errors $g,h$ is the indicator of $g(x)=h(y)$.
It must vanish off the diagonal and take a common value on the
diagonal. A ball of labels with this rule exists below the universal
infinitude threshold for all admissible orders, including unequal
orders. A homeomorphism from the plane into that ball supplies the
claimed size. These are exact compression statements for all logical
matrix entries. No explicit decoder or approximate guarantee for an
external reference is asserted here.
