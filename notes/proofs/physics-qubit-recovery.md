# Approximate recovery after arithmetic control erasure

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The unit control starts uniform and is erased in full. The decoder receives
the residue register, applies a finite isometry, and discards its environment.
Fidelity is the squared overlap with the normalized maximally entangled
logical-reference state. The [exact code guide](physics-phase-code.md)
gives the register ordering and matrix-unit convention.
[Independent review](referee-report-zoom-qubit.md)

## Decoding a fixed encoding

For orthonormal logical columns $J_i$, let $A_\psi=P_\psi J$ be the
block of the encoding in character sector $\psi$ and put
$E_\psi=A_\psi^*A_\psi$. The erased-control channel is
$\rho\mapsto\sum_\psi A_\psi\rho A_\psi^*$. For every positive logical
dimension $K$, the optimum is
$$
F_e=K^{-2}\sum_\psi\bigl(\operatorname{Tr}\sqrt{E_\psi}\bigr)^2.
$$
An arbitrary finite Kraus decoder has the row representation of a
finite isometry. Work in an eigenbasis $u_{\psi i}$ of $E_\psi$.
For each $i$, the vector of diagonal entries across the decoding
Kraus outcomes has norm at most $\|A_\psi u_{\psi i}\|$ by trace
preservation and Cauchy–Schwarz. The triangle inequality bounds the
norm of the sum over $i$. For attainment send the normalized images
of the positive eigenvectors back to their logical eigenvectors,
tagged by character. These images are orthonormal across all sectors.
Complete them to a residue basis and give unused directions separate
environment tags. The effective logical Kraus operators are
$\sqrt{E_\psi}$.

The [Lean module](../../TDCSG/Physics/QubitRecovery.lean) uses the
existing decoder and matrix-unit action. The theorem `entry_eq_sum`
gives the sector channel. Theorems `fidelity_le_polar` and
`exists_fidelity_eq_polar` give the fixed-encoding optimum with the
decoder completed on the whole residue register. The theorem
`polarFidelity_qubit` gives the objective in terms of the sector
Gram determinants. The theorem `sum_sectorEigenvalue` identifies the
corresponding traces with the total encoded column masses. The decoder
bound and attainment hold algebraically for arbitrary columns when
$K>0$. The qubit formula with constant term $1/2$ assumes orthonormal
columns. In general that term is $\sum_\psi\operatorname{Tr}(E_\psi)/4$,
which vanishes for the zero encoding.

## Optimization over qubit encodings

The following calculations are written arguments. For a recovered
channel $\mathcal C$ the half diamond distance is
$\|\mathcal C-\mathrm{id}\|_\diamond/2$, with an untouched reference
allowed. Use the notation
$t_+=\max(0,t)$ throughout.

### Prescribed mean sector masses

At $q=1$ the register has room for one logical state. For $q\ge2$, fix
the sector probabilities $\lambda_i$ on the maximally mixed input. Let $w$
be the total probability of the dimension-one sectors (precisely
full conductors), $m$ their largest probability, zero for an empty
set, and $b=\max(0,2m-w)$. Feasibility is exactly $m\le1/2$.
The best entanglement fidelity on the maximally mixed qubit and the
least half diamond distance from identity are respectively
$$
 F_*=\tfrac12(1+\sqrt{(1-w)^2-b^2}),\qquad 1-F_*.
$$

Indeed the block maps $A_i$ of the encoding have effects
$E_i=A_i^*A_i=\lambda_i(I+v_i\cdot\sigma)$ with Pauli vector $\sigma$,
$|v_i|\le1$, $\sum_i\lambda_i v_i=0$. Nonzero one-dimensional
sectors require unit vectors. Conversely every such list can be
realized by choosing isometries of the supports into the blocks.
Apply the fixed-encoding optimum with $K=2$. Write the effective
Kraus operators $\sqrt{E_i}$ as $a_i I+b_i n_i\cdot\sigma$ with real coefficients.
The cross terms cancel since $\sum E_i=I$. Thus the channel mixes
identity of weight $\sum a_i^2=F_e$ with conjugations by traceless
unitaries. This gives the claimed diamond upper bound, also forced
for any decoder by testing a maximally entangled input and projecting
onto the ideal output.

The objective is now
$\tfrac12(1+\sum_i\lambda_i\sqrt{1-|v_i|^2})$.
By the [polygon argument](physics-period-lift.md#how-far-from-repeated-inputs-must-a-qubit-go)
the forced unit vectors can have minimum weighted resultant $b$,
attainable in a plane. Align all remaining
vectors opposite to it with common length $b/(1-w)$, optimal by
concavity. This is feasible exactly when $b\le1-w$. For $w=1$
use a closed polygon. At uniform weights with $h$ sectors and $p$
one-dimensional sectors, the sharp half diamond loss is $p/(2h)$
when $p\ge2$, zero when $p=0$, and $(1-\sqrt{1-2/h})/2$ for $p=1$
and $h\ge2$. In particular the balanced-average qubit at three and
four loses $1/2$, at five it loses $3/8$, at six zero. A uniform
mean permits some inputs to have a vanishing sector. The proof
works for arbitrary finite orthogonal dephasings.

### Mean leakage in a lifted register

Take any finite orthogonal sector model. The old space sits inside
the new one sector by sector, as for $q\mid Q$ with the common
unit action. Fix the sector probabilities $\lambda_i$ on the maximally
mixed qubit. Assume every positive sector in the new system has room
for two vectors. Impose a budget on the **mean** squared norm outside
the old space. Let $A$ be the total mass of sectors absent before,
$w$ the total mass of old one-dimensional sectors, $m$ the largest of
those masses (zero for none), $W=1-w$. The missing sectors consume
$A$ and can still absorb a Bloch resultant. The total budget is
$A+e$ with $e\ge0$.

When $m\le w/2$ and $0\le e\le w/2$ the optimal entanglement
fidelity and sharp half-diamond loss for erasure of the control are
$$
 F_*=1-w/2+\sqrt{e(w-e)},\qquad 1-F_*.
$$
Use $E_i=\lambda_i(I+v_i\cdot\sigma)$ as above. The best placement
inside each old line retains its larger eigenvalue (with trace
normalized by two), achieved by aligning a left singular vector.
Thus $s=\sum_{\rm lines}\lambda_i |v_i|\ge w-2e$. For fixed $s$,
concavity gives a contribution at most $\sqrt{w^2-s^2}$ to the
sum of square roots in the preceding fidelity formula. Set all
line-sector lengths to $s/w$ if $w>0$, close the weighted polygon,
take zero vectors elsewhere and align as above. This achieves both
optima simultaneously by the polar decoder. At larger $e$ take
a perfect code. At five lifted to ten with uniform weights,
$w=3/4$ and $A=0$. Mean leakage $3/8$ suffices for exact recovery
and $0$ forces optimal half-diamond error $3/8$.

For $m>w/2$ put $n=w-m$, $s=\max(0,w-2e)$.
For a feasible budget the sharp value of $2F_*-1$ is the maximum over
$$
 s/2\le x\le m,\quad 0\le s-x\le n,\quad 2x-s\le W
$$
of
$$
 \sqrt{m^2-x^2}+\sqrt{n^2-(s-x)^2}+\sqrt{W^2-(2x-s)^2}.
$$
Scaling all Bloch vectors down gives the minimum allowed $s$.
Take $x$ to be the weighted length of the largest sector.
The other line sectors contribute at most the middle term by
concavity, and all remaining sectors must absorb a resultant of
length at least $\max(0,2x-s)$. Values $x<s/2$ cannot improve on
$s/2$ because the first two terms increase up to $ms/w$ and the
last is bounded by $W$. For $x\ge s/2$ put all other line vectors
antiparallel to the largest with equal normalized lengths, and
distribute the remaining resultant uniformly in normalized length
over the complementary sectors. Drop zero-mass terms as needed.
Feasibility is $\max(0,s-2n)\le W$, equivalently
$e\ge\max(0,m-1/2)$.
In particular $3\to6$ has $m=w=W=1/2$, $n=0$, so
$F_*=1/2+2\sqrt{e(1/2-e)}$ up to $e=1/4$. A perfect code needs
only $1/4$ mean leakage here, whereas worst-input leakage is
at least $1/2$.

### Worst-input leakage without missing sectors

Keep the lifted model above, with
$A=0$. Put $0\le\delta\le1$ as a bound on the maximum squared norm
outside the old space over *all* unit logical inputs. Let $F$ denote
the best entanglement fidelity. As above the optimal half-diamond
loss is $1-F$. In the balanced case $m\le w/2$ the mean-budget
formula already applies with $e=\min(\delta,w/2)$. Its polygon
construction has scalar leakage, so is sharp in the worst-input
model too.

In the dominant case $m>w/2$, $n=w-m$, $W=1-w$, the problem is
feasible exactly for $\delta\ge(2m-1)_+$. Perfect recovery occurs
precisely from $\delta=m$ onward. For intermediate budgets and
$m<1$, set
$$
 x=m-\delta,\qquad
 y=\max\left(n-\delta,\ \frac{nx}{1-m}\right).
$$
Then
$$
 2F-1=\sqrt{m^2-x^2}+\sqrt{n^2-y^2}+\sqrt{W^2-(x-y)^2}.
$$
If $m=1$ then only $\delta=1$ is feasible and $F=1$. In
particular the three-to-six lift with equal unit-sector weights
gives $F=1/2+\sqrt{\delta(1-\delta)}$ up to $\delta=1/2$.
The five-to-ten lift with uniform weights has the same fidelity curve
for mean and worst-input leakage.

**Upper bound.** Write $X$ for the length of the dominant effect's
weighted Bloch vector and $Y$ for the sum of the lengths of the
other line effects. A line retains a positive operator of rank
at most one under the effect. Testing on its kernel bounds
$\delta\ge m-X$. Taking the normalized trace of total leakage
gives $X+Y\ge w-2\delta$. Closure gives $X\le1-m$, hence necessity.
The fidelity calculation and concavity give
$$
 2F-1\le \sqrt{m^2-X^2}+\sqrt{n^2-Y^2}
       +\sqrt{W^2-(X-Y)_+^2}.
$$
If $y=nx/(1-m)$, combine the last two terms by the triangle
inequality for the planar vectors with vertical components
$Y,(X-Y)_+$ and the displayed square roots as horizontal
components. Their lengths sum to $1-m$, so the horizontal sum
is at most $\sqrt{(1-m)^2-X^2}$. The resulting bound decreases
with $X\ge x$. If $y=n-\delta>nx/(1-m)$, take $Y\ge y$ first.
At $X=x$ the last two terms are decreasing for $Y\ge y$ by
the same concave maximization. Increasing $X$ at fixed $Y$ can
only worsen the bound. For $Y<y$ use $X\ge x+y-Y$. Increasing
$X$ from $x$ by $y-Y$ and decreasing $Y$ by this amount reduces
the first two terms together, because $x/m\ge y/n$ and
$\sqrt{1-u^2}$ is concave. The last term only decreases.
This second case has $n,W>0$, since $x\le1-m$, $m>n$ and if
$W=0$ the proportional term equals $x$.

**Attainment.** One has $0\le y\le\min(x,n)$ and $x-y\le W$.
Assign the dominant vector length $x$, distribute $y$ oppositely
over the other lines proportional to their masses, and distribute
$x-y$ in that same direction over the free sectors. Align each
old line with its larger singular direction. In one common
basis the total leakage is diagonal with entries $m-x=\delta$
and $n-y\le\delta$. All fidelity inequalities are equalities.
A zero-size group needs no allocation. A vanishing vector still allows the choice of its lost direction.

### Worst-input leakage with missing sectors

With the same assumptions now let $A$ be total mass in
previously absent sectors, $W=1-A-w$ the mass in previously
two-dimensional or larger sectors. Each occupied new sector still has
room for two. Write $e=\delta-A$. The balanced case $m\le w/2$
again has the mean-budget optimum with this $e\ge0$, since the missing
effects can be scalar. For $m>w/2$, $n=w-m$, the exact feasibility
condition is
$$
 \delta\ge\max(A,2(m+A)-1).
$$
Perfect recovery is possible from $\delta=A+m$ onward. In the
intermediate range put $b=m-e>0$. The sharp value $2F-1$ is
the maximum of
$$
 \sqrt{m^2-x^2}+\sqrt{A^2-(b-x)^2}
 +\sqrt{n^2-y^2}+\sqrt{W^2-(b-y)^2}
$$
on the polygon cut out by
$$
 0\le x\le b,\quad b-x\le A,\quad
 0\le y\le \min(n,b),\quad b-y\le W,\quad
 x+y\ge w-2e.
$$
Without the last constraint use $x=mb/(m+A)$ and $y=nb/(n+W)$.
If that fails, take $x+y=w-2e$ and maximize a concave function
on the remaining closed interval. Indeed, the unconstrained pair
lies in the rectangle defined by the first four inequalities. Each
pair of square roots is maximized by proportional allocation by
the triangle inequality. From any point with strict slack in the
sum constraint, the segment towards this maximizer reaches the
constraint line without decreasing the objective. Zero masses are
handled by continuity or deletion of the identically zero terms. Feasibility
and $b>0$ ensure both denominators above are positive.

**Proof.** The normalized trace bounds $\delta\ge A$. Use $X,Y$
as in the no-missing case. Let $U$ be the norm of the *combined*
weighted Bloch vector of the largest old line and all missing
sectors. On a logical unit vector killed by projection to that
old line, those sectors together lose at least $m+A-U$.
Thus $U\ge b$, and $U\le n+W$ by closure. This proves the other
necessary condition. The sum of the lengths of the missing
vectors is at least $(b-X)_+$, and of the free vectors at least
$(b-Y)_+$. Hence the displayed objective at $(X,Y)$ with positive
parts on both deficits is an upper bound by concavity. Trace gives
$X+Y\ge w-2e=b+n-e$.

Clamp $X,Y$ down to $b$ when larger. This only improves the
bound except that the sum constraint might fail. In that case
put $p=n-e>0$. If $X>b$ and $Y<p$, replace the pair by $(b,p)$.
Moving $p-Y$ from $X$ to $Y$ cannot decrease the sum of the
first and third square roots, since $b/m\ge p/n$. Then decrease
$X$ to $b$. Here $n>0$. Both other terms can only increase. If $Y>b$
and $X<p$ use $(p,b)$ by the same argument since $b/n\ge p/m$.
The new deficits remain admissible. Both variables exceeding $b$
cannot cause a failure since $p<b$. This proves the claimed
upper bound by a point in the displayed polygon.

Conversely take $x$ on the positive axis for the largest sector,
and $b-x$ in the same direction split proportionally among
missing sectors. Put $y$ and $b-y$ on the negative axis in the
other lines and free sectors respectively, again split proportionally.
All effects sum to the identity. Align with the old lines so that
the dominant loses on the negative input and the other lines on
the positive input. The two leakage eigenvalues are
$A-(b-x)+m-x=\delta$ and $A+(b-x)+n-y\le\delta$. This realizes
the objective. When a Bloch vector vanishes the corresponding
choice of lost direction is still allowed. The polygon contains
$(b,\min(n,b))$ whenever $b\le n+W$. Thus feasibility is exact.
For perfect recovery all effects are scalar. The dominant old line
requires leakage at least $A+m$. Opposing lost directions for that
line and all other lines attain this bound. The best half-diamond
loss is again $1-F$.

## Period and boundary checks

The old sector dimensions at three and five are $(2,1)$ and
$(2,1,1,1)$. After lifting they become $(4,2)$ and $(4,2,2,2)$,
as in the [period lift](physics-period-lift.md). Use uniform masses.

| Lift | Sharp mean fidelity | Sharp worst-input fidelity |
| --- | --- | --- |
| $3\to6$ | $1/2+2\sqrt{e(1/2-e)}$ up to $e=1/4$ | $1/2+\sqrt{\delta(1-\delta)}$ up to $\delta=1/2$ |
| $5\to10$ | $5/8+\sqrt{e(3/4-e)}$ up to $e=3/8$ | $5/8+\sqrt{\delta(3/4-\delta)}$ up to $\delta=3/8$ |

The three-to-six construction uses opposite weighted vectors of length
$1/2-\delta$ and has leakage spectrum $(\delta,0)$. For five to ten,
the three old lines form an equilateral closing triangle whose vectors
have length $1/4-2\delta/3$. Its leakage spectrum is $(\delta,\delta)$.
At zero leakage the fidelities are $1/2$ and $5/8$, respectively.
At $\delta=1/8$ they are $1/2+\sqrt7/8$ and $5/8+\sqrt5/8$.
Each curve is constant at one beyond its displayed interval.

For a missing-sector boundary test, take $(m,n,A,W)=(9,3,4,4)/20$
and $\delta=3/10$. Then $b=n+W=7/20$ forces $y=3/20$.
The sum constraint changes the proportional solution to $x=1/4$.
Both leakage eigenvalues equal $3/10$ and
$2F_*-1=(\sqrt{14}+\sqrt3)/10$. A separate numerical check found
no violations among 24,000 feasible noncollinear effect lists, including
2,036 missing-sector and 2,798 no-missing dominant intermediate cases.

## Scope

Lean checks the fixed-encoding decoder problem. The mass-constrained
optimization, half diamond distance, period embeddings and lift
curves are written arguments. A next formal step is to characterize the
realizable two-dimensional Gram operators by their rank and prescribed
trace, then prove the weighted polygon optimization.
For nonorthogonal detector states, the matrix units can retain
cross-sector terms. This changes the first step of the decoder proof.

## Lean verification

Build the public module with

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.QubitRecovery
~~~

The existing modulus-six code specializes the fidelity definition
to one. The same public imports expose the spectral formula at modulus
three and polar attainment at modulus ten.

~~~lean
import TDCSG.Physics.QubitRecovery
import TDCSG.Physics.PhaseCode

open TDCSG.Physics.PhaseCode TDCSG.Physics.QubitRecovery

example : fidelity (pair 6) sixDecoder = 1 :=
  fidelity_eq_one_of_recovers six_recovers

example (J : Fin 2 → Register 10) :
    ∃ (B : Type) (_ : Fintype B) (D : Decoder 10 2 B), fidelity J D = polarFidelity J :=
  exists_fidelity_eq_polar J

#print axioms entry_eq_sum
#print axioms fidelity_le_polar
#print axioms exists_fidelity_eq_polar
#print axioms sum_sectorEigenvalue
#print axioms polarFidelity_qubit
~~~
