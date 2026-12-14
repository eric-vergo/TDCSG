# Worst-input recovery from overlapping records

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

In the [model with commuting effects](physics-record-holonomy.md) let
$\rho_i$ be the state lost on letter $i$. The erased states themselves
can fail to commute. Put
$$
 f(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1,\qquad
 g=\max_\sigma\min_i f(\rho_i,\sigma)^2 .
$$
One decoder achieves **worst squared entanglement fidelity $g$ and
half diamond error $1-g$**, both optimal. A readable flag for perfect
success generally has smaller probability. For three trine records the
two-use optimum is $1/2$ on the repetition code and $1/4$ on all nine
letters, even with joint decoding.

Lean proves the center criterion, the complex Gram splitting and the
sharp phase-family optimizations below. The channel reductions, trace
norm claims, general product law and witness bounds are written proofs.

Environment duality gives the optimal worst-input fidelity.
The equality of minimum half diamond error and minimum worst-input
infidelity holds for every finite-dimensional noise channel with fixed
encoding. [Bény and Oreshkov, Theorem 1](https://arxiv.org/abs/0907.5391) ·
[Picozzi, Eq. (3)](https://arxiv.org/pdf/2611.07344#page=2)

Here the visible block structure gives a direct decoder with a bound on
its ancilla dimension, a sharp witness count and explicit phase examples.
The sandwiched Rényi radius of order $1/2$ is
$-\log g=\min_\sigma\max_i\widetilde D_{1/2}(\rho_i\|\sigma)$
since $\widetilde D_{1/2}=-2\log f$ on states.
[Müller-Lennert et al., p. 9](https://arxiv.org/pdf/1306.3142#page=9)

## Model and center

There are $K\ge1$ letters and $m\ge1$ visible sectors. Encode by
$$
 |i\rangle\longmapsto\sum_{j=1}^m\sqrt{x_{ij}}\,|i,j\rangle e_j,
 \qquad \rho_i=\sum_j x_{ij}|e_j\rangle\langle e_j|.
$$
The rows are probabilities, occupied visible labels are orthonormal,
and the erased unit vectors $e_j$ may have complex overlaps. The
whole record is lost, with no flag. In an orthonormal record basis
$b$ the noise Kraus maps send $|i\rangle$ to
$\sum_j\sqrt{x_{ij}}\langle b,e_j\rangle|i,j\rangle$.
Commuting effects with orthogonal visible sector ranges give this form
by simultaneous diagonalization. A collision of occupied visible labels
can invalidate it. There is no further unknown word or erasure.
Optimize over one fixed trace-preserving decoder on the visible labels,
allowing a finite ancilla and arbitrary finite untouched references.

Take centers on the record span of dimension $d\le m$. Write a unit
purification as a $d$-row matrix $A$ with $AA^*=\rho$.
For a fixed purification of $\sigma$, the largest real overlap with a
purification of $\rho$ equals $f$. Indeed each purification is
$[\sqrt\rho,0]U$ by singular value decomposition, after padding both
to the same width at least $d$. The resulting trace pairs the singular
values of $\sqrt\rho\sqrt\sigma$ with diagonal entries of a unitary.
Their moduli are at most one and alignment attains the sum. This also
bounds absolute overlap. Compactness and continuity give a maximizing
center, and $I/d$ gives $r=\sqrt g\ge1/\sqrt d$.

Dilate any decoder to an isometry followed by discarding its ancilla
(stack its Kraus maps). Write $v_i$ for the joint ancilla and erased
record vector left by projecting the decoded image of $i$ onto output
$i$. On the reference input $\sum_i\sqrt{p_i}|i,i\rangle$, projection
onto that input gives $\sum_i p_i v_i$. For any $s>0$,
$$
 \forall p,\quad \Big\|\sum_i p_i v_i\Big\|^2\ge s^2
 \quad\Longleftrightarrow\quad
 \exists\,\|\chi\|=1,\quad \forall i,\quad
 \Re\langle\chi,v_i\rangle\ge s .
$$
Take the point $t$ nearest zero in the real convex hull. Differentiating
toward each vertex gives $\Re\langle t,v_i\rangle\ge\|t\|^2$.
Normalize $t$ for the forward implication and use Cauchy–Schwarz
for the converse. [RecordRadius](../../TDCSG/Physics/RecordRadius.lean)
proves `worst_iff_center` and `selectable_iff_center`. The latter allows
independent choices from arbitrary sets of amplitudes.

Now $|i\rangle\chi$ pairs with the full decoded image, a purification of
$\rho_i$, so the right side forces $s\le r$ by taking the record marginal
of $\chi$. Thus some reference input has fidelity at most $g$.
Testing the ideal projector gives half trace distance at least $1-g$
(the positive and negative parts of the trace-zero difference have
equal trace), hence the same lower bound on half diamond distance.

## Equal overlaps and the decoder

Fix an optimal center and a purification $\chi$ of width $m$.
For each $i$ choose a purification $v_i$ of $\rho_i$ with **exact**
complex overlap $\langle\chi,v_i\rangle=r$. In the singular bases
above one unitary gives overlap $f_i\ge r$ and a cyclic permutation
with zero diagonal gives zero for $m\ge2$. Join them by a unitary path
(diagonalize their relative unitary and scale its eigenangles).
Continuity of the modulus and a global phase give $r$.
For $m=1$ all records coincide and $r=1$.

These choices are realized by $|i,j\rangle\mapsto|i\rangle U_i|j\rangle$
for a unitary $U_i$ on $m$ ancilla labels, since purifications of one
state differ by an ancilla unitary. The decoder Kraus maps take the
ancilla rows of this isometry. Unused visible dimensions can be mapped
separately with fresh tags. No extra doubling is needed on the occupied
space. Alternatively a disjoint copy of each aligned purification with
amplitudes $r/f_i,\sqrt{1-(r/f_i)^2}$ also works. Its copy label can
depend statistically on $i$.

On every matrix unit $|i\rangle\langle k|$ the multiplier is
$$
 \langle v_k,v_i\rangle
   = g+\langle v_k-r\chi,v_i-r\chi\rangle .
$$
This is `identity_split` in Lean. For $g<1$ divide each residual by
$\sqrt{1-g}$ to obtain unit vectors $\xi_i$. Their Gram channel
$\Phi$ has diagonal Kraus maps with entries $\langle b,\xi_i\rangle$
for a joint environment basis $b$. Thus the logical channel is
$g\,\mathrm{id}+(1-g)\Phi$, including every reference extension.
At $g=1$ it is identity. This gives fidelity at least $g$ on every
pure reference input and half diamond error at most $1-g$. Indeed
a channel tensored with identity has trace norm operator bound one
by duality, since its adjoint compresses $X\otimes I$ by an isometry.

**A segment.** For endpoints $a,b$ put $F=f(\rho_a,\rho_b)$.
Align both with any test center. Their sum has norm at most
$\sqrt{2+2F}$, bounding the smaller overlap by half that.
Conversely normalize the sum of a maximally aligned pair to attain the
bound. Intermediate mixtures preserve the lower bound by purifying
both mixture and center with matching square-root weights in orthogonal
flags. Hence $g=(1+F)/2$. The positive triangle in the holonomy guide
has $F=7/15$ and half diamond loss $4/15$. Its middle letter affects
mean fidelity but leaves this optimum unchanged.

## A readable success flag

Suppose a decoder must also announce an exact success branch
$p\,\mathrm{id}$ on every input. Its highest possible probability is
$$
 p_*=\max\{\operatorname{tr} S:0\le S\le\rho_i\ \text{for every }i\}.
$$
In an isometric implementation the success component on $i$ must equal
$|i\rangle a_i$. Preservation of every matrix unit gives
$\langle a_k,a_i\rangle=p$, so all $a_i$ are one vector. Its erased
marginal is a common $S$, since tracing out the orthogonal success and
failure flags removes cross terms. Conversely purify $S$ with a common
vector, and each $\rho_i-S$ in a separate failure block. Their direct
sum purifies $\rho_i$, so a padded decoder realizes the flag.

In fact
$$
 g\ \ge\ p_*+(1-p_*)/K.
$$
For that decoder the squared norm of the weighted sum is
$p_*+(1-p_*)\sum_i p_i^2$. Equivalently its unflagged channel mixes
identity with complete dephasing. Thus a readable exact-success branch
cannot have weight $g$ unless recovery is perfect. Equality in the bound
holds for $\rho_i=p|0\rangle\langle0|+(1-p)|i\rangle\langle i|$,
$i=1,\ldots,K$, $K\ge2$. Here $p_*=p$ by the common support,
and averaging aligned purifications bounds $g$ above by
$[K+K(K-1)p]/K^2$ since every pair has root fidelity $p$.
For distinct pure records $p_*=0$. Reading the identity Kraus branch
in the preceding section would in general require joint access to
the lost record and decoder ancilla.

## Sharp number of witnesses

At most **$d^2$ letters** suffice to keep the same optimum. For any
$s>r$ the sets $f(\rho_i,\sigma)\ge s$ have empty intersection.
They are convex by using orthogonal flags for a mixture of centers
and the same mixture of their aligned purifications of $\rho_i$.
Choose a minimal empty subfamily. For each omitted constraint choose
a point satisfying all the others. More than $d^2$ points in the
trace-one affine space have an affine dependence. Normalize its positive
and negative parts to obtain disjoint convex combinations giving one
point. Each constraint holds on at least one combination, impossible.
Take $s\downarrow r$ and keep a recurring subfamily by finiteness.
Use the original ambient space throughout. Projecting a center onto
the remaining support and normalizing can only improve its overlaps.

The bound is immediate for $d=1$. For sharpness in $d\ge2$, put $\omega=e^{2\pi i/d}$, $X|j\rangle=|j+1\rangle$
modulo $d$, $Z|j\rangle=\omega^j|j\rangle$, and $W_{ab}=X^aZ^b$.
Choose a unit $v$ with every $\langle v,W_{ab}v\rangle\ne0$.
The product of their squared moduli is a nonzero real polynomial
(each factor is nonzero on an eigenvector), so some vector works
after normalization. Use a dedicated visible sector for each pure
record $P_{ab}=W_{ab}|v\rangle\langle v|W_{ab}^*$.
The $W_{cd}$ are a trace-orthogonal basis by the shift and geometric
sum rules. Conjugating one by $W_{ab}$ multiplies it by
$\omega^{bc-ad}$. Every coefficient of $|v\rangle\langle v|$ is
nonzero, so summing its conjugates against conjugate characters
recovers each basis direction. Thus the $P_{ab}$ are independent
and average to $I/d$. Their squared fidelities with a center are its
trace pairings with them. The best minimum is $1/d$ by averaging.
After dropping one, solve for a Hermitian $H$ with pairings $1$ on
the retained projectors and $1-d^2$ on the omitted one. This real
basis gives a unique solution, traceless by averaging. Then
$I/d+\epsilon H$ is positive for small $\epsilon>0$ and improves
every remaining pairing.

## Two kinds of repetition

**Independent inputs.** With product noise and the entire Cartesian
alphabet, $g(\{\rho_i\otimes\tau_j\})=g(\{\rho_i\})g(\{\tau_j\})$.
The product center gives the lower bound by the product rule for
singular values. To include entangled centers in the converse use
$$
 f(\rho,\sigma)^2=\inf_{H>0}
  \operatorname{tr}(\rho H)\operatorname{tr}(\sigma H^{-1}).
$$
Apply Cauchy–Schwarz to aligned purification matrices multiplied on
the left by $H^{1/2}$ and $H^{-1/2}$. For invertible states take
$H=\rho^{-1/2}(\rho^{1/2}\sigma\rho^{1/2})^{1/2}\rho^{-1/2}$.
Then $H\rho H=\sigma$ and both traces equal $f$. For singular states
add $\epsilon I$ to both, use those optimizers, decrease both traces
to the original states and take the limit by continuity.

For each $\eta>0$ some finite convex combination of
$W_{i,H}=\operatorname{tr}(\rho_i H)H^{-1}$ lies below $(g+\eta)I$.
Otherwise separate their convex hull from the open convex set
$Y<(g+\eta)I$ in the real Hermitian space. The nonzero separator
with larger values on the hull is positive semidefinite by testing
arbitrarily negative rank-one directions. Normalize it to trace one.
Its pairing with every $W_{i,H}$ is at least $g+\eta$, contradicting
the formula for this center. Tensor two such combinations. Each product
term is a witness with $H\otimes H'$ for the product family. For every
joint center its smallest squared fidelity is at most the expectation
of this tensor combination, at most $(g_1+\eta)(g_2+\eta)$.
Let $\eta\downarrow0$. Hence $k$ independent uses cost $1-g^k$
in optimal half diamond error even with a joint decoder.

**One letter repeated.** Restrict instead to the logical isometry
$|i\rangle\mapsto|i\rangle^{\otimes k}$ for $k\ge1$. Remove duplicate
record states and let $L\ge2$ remain. Write $F_{ij}=f(\rho_i,\rho_j)$,
$F=\max_{i\ne j}F_{ij}$ and $g_k=g(\{\rho_i^{\otimes k}\})$. Then
$$
 (L-2+2/(1+F^k))^{-1}\le g_k
 \le \frac1L+\frac2{L^2}\sum_{i<j} F_{ij}^k .
$$
Align a maximizing pair and divide its sum by $1+F^k$ to have
overlap one with both. Add one purification per other state in
separate orthogonal ancilla blocks. Normalizing this sum proves the
lower bound. Conversely align all letters to any center and bound
the smallest overlap by the norm of their average. Expanding its
square gives the upper bound. Distinct states have $F<1$ by the
equality case of Cauchy–Schwarz on purifications. Thus $g_k\to1/L$,
and for a unique maximizing pair with $F>0$ the bounds give
$g_k=1/L+2F^k/L^2+o(F^k)$. When $L=1$ all powers give one.

## Cyclic phases and a disk realization

Consider pure records with coordinates $\sqrt{q_j}\chi_{ji}$ for a
probability vector $q$ and unit phases $\chi_{ji}$. Tracing out the
record applies the diagonal unitary with phases $\chi_{ji}$ with
probability $q_j$. Assume $\chi^*\chi=K I$ for $K$ letters.
For any decoder let $v_i$ be its correct-output ancilla columns,
$\|v_i\|\le1$. The reference test gives
$$
 \sum_j q_j\Big\|\sum_i p_i\chi_{ji}v_i\Big\|^2.
$$
At uniform $p$ the unweighted sum of squares is
$K^{-1}\sum_i\|v_i\|^2\le1$. Inverting the most probable phase
gives a channel containing identity with weight $\max_j q_j$.
Thus $g=\max_j q_j$. [RecordRadiusPhase](../../TDCSG/Physics/RecordRadiusPhase.lean)
proves `phase_parseval`, `phase_optimal` and `phase_product` for
the joint contraction test. They allow arbitrary nonnegative weights,
with normalization needed for the channel interpretation.

Take $K=3$, $\omega=e^{2\pi i/3}$, $\chi_{ji}=\omega^{ji}$,
$z=u e^{i\theta}$, $0<u\le1/2$, and $q_j=(1+2\Re(\omega^{-j}z))/3$.
The Gram matrix is circulant with first row $(1,z,\bar z)$.
Its entrywise $k$th power gives the repeated-letter Gram matrix,
equivalently the same construction at $z^k$. Hence
$$
 g_k=\frac{1+2u^k\max_{j=0,1,2}\cos(k\theta-2\pi j/3)}3.
$$
[RecordRadiusThree](../../TDCSG/Physics/RecordRadiusThree.lean)
checks the distribution, all Gram entries, repetition and the maximum
at a supplied heaviest index (`triad_optimal`). The real maximum is
`triad_real`. At $z=-1/2$ the coefficient $(3g_k-1)/u^k$ is one
for odd $k$ and two for even $k$. See `trine_two` and `trine_joint`
for the two-use comparison.

At $z=(3+4i)/10$ the coefficient is dense in $[1,2]$ despite the
same pairwise fidelities. A rational turn angle would make
$2\cos\theta=6/5$ a root of a monic integer polynomial by the
recurrence $P_0=2,P_1=x,P_{n+1}=xP_n-P_{n-1}$ and $P_n(x)=2$
at a full return. A rational root must be integral. The irrational
multiples are dense modulo one since pigeonholing gives positive
multiples arbitrarily close to a full turn from either side and
their successive multiples form arbitrarily fine nets. The continuous
maximum of the three cosines ranges from $1/2$ to one. The loop
product $z^3$ is invariant under all letter rephasings.

For a physical permutation realization take a noncentral site strictly
inside an order-three disk of positive radius. One turn $T$ permutes
the site and its two images cyclically. The same works with $n/3$
turns at order $n$ divisible by three. With site kets $|s\rangle$ in
orbit order, set $b_j=3^{-1/2}\sum_{s=0}^2\omega^{-js}|s\rangle$,
so $Tb_j=\omega^j b_j$. Prepare $\sum_j\sqrt{q_j}b_j$ and apply
$T^i$ coherently controlled by the retained letter $i$, then erase
the orbit register. This realizes the model with a dedicated visible
sector per letter. It requires a superposed seed and letter-controlled
words. A single unknown collective word acting on one common record
would leave the records identical. If a lift takes each site fiber to the next
and satisfies $U^3=-I$, replacing it by $-U$ gives an ordinary cycle
on the three vectors transported from a unit seed in one fiber.
The induced letter phases can be undone and cancel around the loop.
A central sign by itself cannot explain the
phase signal.

## Verification

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.RecordRadiusThree
```

```lean
import TDCSG.Physics.RecordRadiusThree

open TDCSG.Physics.RecordRadius

#check trine_two (e := (1 : ℂ)) norm_one
#check trine_joint (e := (1 : ℂ)) norm_one
#print axioms selectable_iff_center
#print axioms identity_split
#print axioms phase_product
#print axioms triad_repeat
#print axioms triad_optimal
```
