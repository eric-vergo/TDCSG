# How many site orbits does collective memory need?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

An unknown common motion can relabel sites but preserves the orbit
of each site. The number of available orbits affects even the second
term in the number of logical bits. For $m$ distinguishable registers,
at most $s$ flagged erasures and $t$ other faulty positions, write

$$
 e=s+2t,\qquad c=(m-2e)_+,\qquad L=1+\log_2(m/b),\qquad 1\le b\le m .
$$

**Conditional rate.** With the matching hypothesis below, the largest
exact logical dimension $K$ on $b$ infinite site orbits satisfies
$$
 \log_2 K=c\log_2(m/L)+O(m).
$$
The error in bits is uniform in $b,s,t$. When $c=0$, $K=1$ exactly.
For one orbit the loss relative to $m$ available orbits is
$c\log_2\log_2 m+O(m)$ for $m\ge 2$. At $b=m$ the result recovers the
[unrestricted leading rate](physics-collective-memory.md). The error
term leaves constant factors in $L$ unresolved.

The rate is a written argument. [Lean](../../TDCSG/Physics/WeightedOrbit.lean)
proves the finite weighted inequality used in its converse, including
a complex linear operator version. That inequality has independent
content for a selected component of a state whose reduced density
matrices satisfy upper bounds. Exact correction of that component is
unnecessary.

## Error model and matching hypothesis

Each slot has an orthonormal basis of sites with counting measure.
The unknown motion acts by the same permutation in every slot, possibly
with one unit phase per site. In the disk model this is a disk word or
its lift on one moving-frame line. Faults on the affected slots may be
joint and interleaved with the motion. The decoder knows the erasure
locations. One decoder per flag must recover exactly, including a
logical reference. The input uses sites from $b$ infinite orbits, called
colours. This model concerns point registers. A photograph with one
occupation bit per physical offset has a different erasure channel.

For the converse assume **joint finite matching**. On any finite list
of distinct sites a single allowed motion can send them to any distinct
sites of their respective colours. In the lifted model choose a base
frame in each orbit and transport it once to each site. Require that,
in those frames, the matching can prescribe independent signs, including
the all-positive prescription. This is automatic for unrestricted
signed permutations within colours. For disk words it is a hypothesis.
One needs the specified action only at the sites, including any rim
sites in the list.

The same rate holds under the weaker input promise that each basis
string used by the encoder has at most $b$ colours. Here matching must
hold jointly on finite probes across the entire allowed site set.
Separate matching within each orbit would fail. For example, apply
the same signed permutation on each of many copies of one alphabet.
For fixed $x$ the columns $|i,x\rangle^{\otimes m}$ preserve arbitrary
superpositions of copy labels $i$ at zero loss. The common output
letter and common phase carry no information about $i$. Each input
string has only one colour.

## A finite inequality for two cuts

Let a unit vector have coefficients $w_{ixyz}$ on $R,X,Y,Z$, where
$R$ has dimension $K$. A cut means arranging these coefficients as a
matrix with prescribed row and column indices. Assume
$$
 \rho_{RX}\le a I_R\otimes\sigma_X,\qquad
 \rho_{RY}\le a I_R\otimes\tau_Y,\qquad a=1/(Kp),\quad p>0,
$$
where the positive semidefinite matrices $\sigma,\tau$ have trace
at most one. Diagonalize them, with positive eigenvalues $s_x,t_y$.
Null directions have zero coefficients since the corresponding
marginal diagonal is a sum of squares.

Write $M$ for the matrix with rows $(x,i)$ and columns $(y,z)$,
and $N$ for rows $(y,i)$ and columns $(x,z)$. Both act linearly on
the **conjugate** column spaces. For instance $N(\bar x\otimes\bar z)$
is the contraction against $x\otimes z$. Since the row Gram of $M$
is the first marginal up to index order, scaling rows by
$1/\sqrt{s_x}$ bounds the Gram by $aI$. The matrix and its adjoint
have the same operator norm. Thus for every column vector $v$,
$$
 Q_s(Mv):=\sum_{x,i}|(Mv)_{xi}|^2/s_x\le a\|v\|^2,
 \qquad Q_t(Nv')\le a\|v'\|^2
$$
with the second inequality on the other domain. The domains may retain
all directions, including null directions of the opposite marginal.

Suppose a finite group of order $h$ acts unitarily on $X$, permutes
the basis of $Z$ freely and fixes $R,Y$ pointwise. Suppose it fixes
the joint vector. Then $N$ is unchanged by precomposition with the
conjugate action on $X\otimes Z$. For each $x,z$ the vectors
$\overline{gx}\otimes\overline{gz}$ are orthonormal because the
$gz$ are distinct. This holds in any eigenbasis of $\sigma$.
If their common image is $u$, their sum has squared norm $h$ and
image $hu$. Consequently $h^2 Q_t(u)\le ah$. This is
`commonImage`. Its hypotheses allow arbitrary orthonormal preimages.

Set $W_z(x,y)=\sum_i |w_{ixyz}|^2$. Apply the first operator bound
to one basis vector and the second to the sum above. Then
$$
 \sum_x W_z(x,y)/s_x\le a,\qquad
 \sum_y W_z(x,y)/t_y\le a/h .
$$
For fixed $z$ the arrays $W_z t_y/s_x$ and $W_z s_x/t_y$ have sums
at most $a$ and $a/h$ respectively. Their entrywise geometric mean
is $W_z$. Cauchy–Schwarz and normalization give
$$
 \sqrt h\sum_{x,y}W_z(x,y)\le a,\qquad
 \boxed{Kp\sqrt h\le |Z|}.
$$
These are `slice` and `postselection`. The theorem `operatorBound`
combines them with the linear map argument, starting at the two
weighted norm bounds and the preimages.

If the orbit of $z$ has size $h_z$, use one representative per
distinct translate. The same argument gives
$Kp\le\sum_z h_z^{-1/2}$ by `variableOrbit`. For example, under
simultaneous permutation of three letters on the nine ordered pairs,
the three equal pairs have orbit size three and the other six have
size six. The bound is $\sqrt3+\sqrt6$. A fixed string alone gives
no gain. In the free case even a large group register need only
contribute on one of the cuts.

## Reduction to a finite alphabet

Use the [Knill–Laflamme criterion](https://arxiv.org/abs/quant-ph/9604034).
An operator compresses to a scalar when its matrix between logical
columns is a multiple of the identity. For each set $I$ of up to $e$
positions, the tests include every matrix unit on $I$ tensored with
a common relative motion on the rest. Indeed, use up to $s$ of those
positions as the same erasure flag in both errors. Split the remainder
between the two fault sets of size at most $t$. Erased Kraus products
supply the erased matrix units. On the other affected positions local
unitaries absorb the fixed motion and span the matrix units, using a
reflection for a site projection and a swap for an off-diagonal unit.
Conversely, in a relative product each slot outside the union of
the flag and two fault sets sees a common motion. The construction
below tests arbitrary local operators on the union.

It suffices to bound finite logical subspaces with isometric encoding.
For a mixed exact encoder, each Kraus branch followed by a given
noise channel and recovery contributes a positive Choi matrix to the
rank-one Choi matrix of the identity. Each contribution is proportional
to it. Taking traces shows that the proportionality is the branch
probability, independent of logical input and noise. Normalize a
nonzero branch.

Fix a finite set $D$ of sites and signs on it. Use matching on growing
finite probes to fix $D$ with those signs and send other probed sites
outside the probe. The resulting common words converge weakly to the
diagonal selecting strings supported in $D$ with those multiplicity
signs. This follows first on finite sums of basis vectors and then by
uniform norm one. Inclusion and exclusion on subsets of $D$ select
exact support. Averaging against sign characters also selects the
multiplicity parity of each occupied site in the signed case.
The resulting profile projections partition the basis and compress
to scalars. Project onto one with positive scalar and normalize.
This preserves the logical dimension, with $k=|D|\le m$ and at most
$b$ colours in that profile.

For a permutation $\pi$ of $D$ preserving colour and, where required,
parity, matching implements the literal permutation in the chosen frames.
The projected columns still pass every test
$E_I\otimes\pi^{\otimes I^c}$ above. For a matrix unit
$E_I=|a\rangle\langle d|$, a survivor string $u$ must have
$(d,u)$ and $(a,\pi u)$ in the full profile. This filter is a finite
sum of survivor profiles, including all possible disappearances of
last occurrences. Multiply the approximating survivor operators on
the left by a fixed implementing motion and use weak continuity.
Thus the required sandwich between full profile projections still
compresses to a scalar. This argument needs no group law for the
implementations outside $D$.

## Choosing the surviving positions

First split the positions into two erasable sets $A,B$ and a remainder
$C$ of size $c$. The normalized vector entangling a reference with
the projected columns has product marginals on $RA$ and $RB$ by the
matrix-unit tests. The trivial group with $p=1$ gives $K\le k^c$.
This is the usual [quantum Singleton bound](https://arxiv.org/abs/2010.07902)
on the reduced alphabet. It settles $c=0$.

For $c>0$ choose $f=\lfloor ck/(2m)\rfloor$ letters $F$ of total
expected occupancy at most $c/2$ in the uniform logical mixture.
Averaging over the $f$-subsets gives this bound. Let $G$ permute $F$
within each colour and parity class and fix all other letters. For
class sizes $f_j$ its order satisfies
$$
 h=\prod_j f_j!\ge f!/(2b)^f
$$
by the multinomial count. Coherently record the group element in a
register $S$. For normalized logical columns $v_i$, form
$$
 \Psi=(Kh)^{-1/2}\sum_{i,g}|i\rangle_R |g\rangle_S
                       g^{\otimes m}v_i .
$$
Left multiplication on $S$ and simultaneous relabelling fix this
vector. For every $e$-set $A$ the $RAS$ marginal factors as
$I_R/K\otimes\rho_{AS}$. Indeed each register matrix unit gives
a local operator on $A$ and a relative permutation on its complement.
Tracing out $S$ also gives the factorization on $RB$ for every $e$-set
$B$.

With probability at least $1/2$ the number of positions carrying
letters of $F$ is at most $c$, by Markov's inequality. Every such
string admits at least one $c$-set $C$ covering all those positions.
By averaging there exists a fixed $C$ whose cover event has probability
$p\ge1/(2\binom mc)$. Split the other positions into two $e$-sets
$A,B$ and project onto absence of $F$ from both. Normalize this
component by $1/\sqrt p$. Put $X=AS$, $Y=B$ on the allowed spaces,
and use for $Z$ the strings on $C$ containing all of $F$.
Exact support guarantees this last condition.

The event projector factors across $A,B$. Dropping the opposite
projector under partial trace can only increase the unnormalized
marginal. Compression on the retained side leaves a positive
matrix of trace at most one in place of the old marginal there.
Hence both hypotheses of the finite inequality hold with
$a=1/(Kp)$. The vector remains invariant, $Y$ is fixed pointwise,
and $G$ acts freely on $Z$. Each selected letter occurs there at least
once. Thus
$$
 K\le 2\binom mc k^c/\sqrt h.
$$
The probability enters once because the two estimates are combined
by a geometric mean.

Put $u=kL/m$. For $u\le1$ use $K\le k^c$. Otherwise the excess over
$c\log_2(m/L)$ is at most $c\log_2 u + m+1-\frac12\log_2 h$.
If $f<\sqrt{mb}$, then $c\log_2 u\le cu<2L(\sqrt{mb}+1)=O(m)$.
Here $(1+\log_2 x)/\sqrt x$ is bounded for $x\ge1$. In the other
case $\log_2 h\ge f\log_2(f/b)-O(f)\ge fL/2-O(m)$ and
$f\ge cu/(2L)-1$. The excess is bounded by
$c(\log_2 u-u/8)+O(m)=O(m)$. This estimate allows $c$ close to zero.

## Equal blocks with orbit colours

For the lower bound arbitrary common monomial motions preserving
colour suffice, with any unit phases. Put $q=\lceil L\rceil$,
$k=\lfloor m/q\rfloor$ and $m'=qk$. Choose $k$ distinct sites spread
as evenly as possible over the $b$ colours, with counts $k_j$.
Use fixed product padding in the last $m-m'$ positions. Taking
a matrix element in those slots leaves an arbitrary local operator
on affected data and a common motion elsewhere, even for a joint
fault involving padding.

Partition the first $m'$ ordered positions into $k$ blocks of size
$q$, with $k_j$ blocks of colour $j$. For each partition superpose
uniformly all bijections between blocks and sites of their colour.
Repeat a block's assigned site in all its positions. Distinct coloured
partitions have disjoint basis supports, giving
$$
 N=\frac{m'!}{q!^k\prod_j k_j!}
$$
orthogonal columns before imposing the error conditions.

For any $d\le e$ affected positions the coloured partition of
survivors is invariant under common motion. Each survivor pattern
extends to at most $k^d$ full patterns. Name surviving blocks within
each colour by their first remaining position, and missing blocks
within each colour by first appearance on the affected positions.
Listing these names on the affected set determines the extension.
Greedily keep a column and discard all columns agreeing on survivors
for any affected set. Each step removes at most $D=2^{m'}k^e$ columns
including the chosen one. All cross terms now vanish.

For a diagonal term the coloured equality partition on the affected
positions suffices. Both matrix-unit lists must realize this partition
in the chosen alphabet. A touched block disappears precisely when all
$q$ positions are affected. Otherwise the relative motion must send
the source label to the specified target. On untouched blocks it must
map the remaining source labels bijectively to remaining target labels
within each colour. When these tests pass there are
$\prod_j(k_j-r_j)!$ compatible assignments for $r_j$ touched blocks
of colour $j$. For each source label the phase exponent is $q$ minus
its affected count, zero for a disappeared block. This also covers
$q=1$.

The indicators of these affected patterns have at most $D$ coordinates,
by the same naming count. Apply the [affine Tverberg theorem](https://arxiv.org/abs/1712.06119)
to the retained feature vectors. Among $n$ vectors in $D$ dimensions
there are at least $\lceil n/(D+1)\rceil$ disjoint groups with a common
convex combination. Within each group superpose the corresponding
columns using square roots of the weights. Cross terms still vanish
and all diagonal terms coincide. Thus $K\ge N/(2D^2)$.

Finally $\sum_j\log_2(k_j!)\le k\log_2\lceil k/b\rceil\le kL\le m$,
so $\log_2 N\ge m'\log_2 k-O(m)$. Since $q\le2L$ and $k\ge m/(2q)$,
$\log_2 k=\log_2(m/L)+O(1)$. The unused positions cost at most
$q\log_2 m=O(m)$ bits. For $2e\ge m'$ even the target term is
$O(m)$ and one dimension suffices for the lower estimate.

## Exact controls and limits

Run the [downstream examples](../../scripts/physics/WeightedOrbit.lean) from
the repository root.

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.WeightedOrbit
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/WeightedOrbit.lean
~~~

Two scalar slices with $K=2$, $p=1/2$, $h=4$ attain the scalar
inequality. This tests the relaxation alone. For a complex operator
example let $v=(1,1,1,1)/2$ and use the row $\langle v,\cdot\rangle$
on both cuts. The four vectors $v-e_j$ form an orthonormal basis
and all map to $1/2$. Repeating $v$ four times instead gives squared
output one, exceeding $1/4$. An unequal-orbit example checks the
separate weights. The script also prints the five theorems' axioms.

The passage from marginal domination to weighted norms, the profile
and projection arguments above, the coloured construction and the
asymptotic estimates are written proofs. The group action on a hard
disk register must be justified separately. Approximate correction
would also need control of the error on a selected component of
possibly small probability.
