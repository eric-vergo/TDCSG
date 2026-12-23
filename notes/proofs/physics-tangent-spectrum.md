# How two tangent disks produce reciprocal odd integers

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Count the windings and sides of periodic trajectories of one smooth
disk word.** At tangency the allowed pairs fill a triangle. Closing a
chain of those pairs gives moments of the reciprocal odd integers.
Keeping the sign of the lifted turns changes the growth rate.

![Magnified disk returns beside the winding triangle and its limiting spectrum](../figures/physics/12-tangent-spectrum.svg)

Lean proves the [physical lift and periods](smoothing-tangent.md)
of the boxed itineraries. Compact conjugacy, isolation, the limiting
counts and the spin calculation below have written proofs.
The [Lean experiment](../../scripts/physics/TangentSpectrum.lean)
tests finite instances. Counting **all isolated points** on the plane
requires an extra uniform finiteness theorem, identified below. There is
no bound here on the entropy inside fibres of the full-plane recording.

## The word and the observable

Use centres $0,1$, distance one, and radius $1/2$. The change of
coordinates $z\mapsto2z-1$ gives centres $-1,1$, radius one and
squared-radius width $4h$. In the present coordinates let

$$
 x_h(r)=\frac{1}{1+\exp((r^2-1/4)/h)},\qquad
 A(z)=e^{2\pi iN x_h(|z|)}z,\qquad C(z)=1-z,\qquad T=CA .
$$

Here $h>0$, $q,N$ are positive integers, and a letter at zero turns
counterclockwise through $x_h(r)/q$ turns. Thus $A$ is $qN$ letters.
Conjugating by the half-turn $C$ gives the corresponding block $B=CAC$
about one. **The physical word, left block first, is $BA=T^2$.**
The half-step $T$ exchanges the centres after a block. Its odd powers
include that auxiliary exchange. Each factor is invertible since the
twist preserves radius. With a sharp disk each block is the identity,
including on the rim. The [proved rim coding](smoothing-rim.md) uses
radius one at distance one and a different word.

Use marked fixed points of $T^p$, including all smaller periods dividing
$p$. Do not identify cyclic shifts. Write $z_{i+1}=Tz_i$,
$x_i=x_h(|z_i|)$ and take arguments $\alpha$ in turns in $[-1/2,1/2)$.
At time $i$ record the upper or lower side of $z_i$ (assign the real
axis to the upper side) and the integer

$$
 j_i=Nx_i-\alpha(1-z_{i+1})+\alpha(z_i).
$$

At zero use $\lfloor Nx_i\rfloor$ instead. Let $R_p(N,h)$ count the
**different** cyclic records with a marked start that actually occur.
Several points can give the same record. Let $Z_p(N,h)$ count isolated
fixed points, allowing repetitions of a record. The limit for $R_p$
will need no assumption on those multiplicities.

## An exact subsystem at finite width

For $M\ge1$ let $H_M(a,b)=[a+b\le M+1]$ on $1,\ldots,M$. Suppose

$$
 N\ge3,\qquad 0<h\le\frac{1}{4096N^3},\qquad M=N-2.
$$

Then $T$ on a compact invariant set is conjugate to the two-sided
shift on pairs $(j_i,s_i)$ with

$$
 1\le j_i\le N-2,\qquad j_{i-1}+j_i\le N-1,\qquad s_i\in\{+,-\}.
$$

Every such sequence determines a unique orbit with these signs and
$|x_i-j_i/N|\le1/(4N)$ for every $i$. The shift and orbit have
the same least period whenever periodic. Each periodic point so
obtained is isolated among all fixed points of that iterate.

### Two circles determine a point

Write $\ell(x)=\log((1-x)/x)$ and $\ell_i=\ell(x_i)$.
Since $|1-z_i|=|z_{i-1}|$, the squared radii about $0,1$ at $z_i$
are $1/4+h\ell_i$ and $1/4+h\ell_{i-1}$. Subtract the squared
distance equations. For $z_i=X+iY$ this gives

$$
 X=\tfrac12+\tfrac h2(\ell_i-\ell_{i-1}),\qquad
 Y^2=\tfrac h2(\ell_i+\ell_{i-1})-
      \tfrac{h^2}4(\ell_i-\ell_{i-1})^2.                 \tag{1}
$$

Thus any orbit at **any** width satisfies $x_i+x_{i-1}\le1$,
since $\ell$ is decreasing and $\ell(1-x)=-\ell(x)$.
Conversely a strict gap in the sum on a compact interior region
makes $Y^2>0$ for sufficiently small $h$. Either sign then works.
The triangle is the surviving circle intersection test.

### Uniform bounds on all the boxes

In the displayed boxes $1/(2N)\le x_i\le1-1/(2N)$,
$|\ell_i|\le2N$ and $4\le-\ell'_i\le4N$. The sum gap
$1-x_i-x_{i-1}\ge1/(2N)$ implies $\ell_i+\ell_{i-1}\ge2/N$ by
comparison with $1-x_{i-1}$. Equation (1) now gives

$$
 X,1-X\ge1/3,\qquad
 \frac h{2N}\le\frac hN-4N^2h^2\le Y^2\le2Nh,\qquad
 |Y|\le\frac1{32N}.
$$

For input velocity at most one in the supremum norm,

$$
 |\dot X|\le4Nh,\qquad
 |2Y\dot Y|\le4Nh+16N^2h^2\le5Nh,\qquad
 |\dot Y|\le\tfrac{5\sqrt2}2 N^{3/2}\sqrt h<1/16 .
$$

Both $\alpha(z_i)$ and $\alpha(1-z_i)$ have modulus at most
$3|Y|/(2\pi)$. Their derivatives in these directions are bounded
by $3(|\dot X|+|\dot Y|)/(2\pi)<1/8$, using
$d\arg z=\operatorname{Im}(dz/z)$ in radians.
The update

$$
 x_i\longmapsto
 \frac{j_i+\alpha(1-z_{i+1})-\alpha(z_i)}N                    \tag{2}
$$

therefore maps the complete product of closed boxes in
$\ell^\infty(\mathbb Z)$ strictly inside the coordinate bounds,
with Lipschitz constant at most $1/(4N)$. Use the chosen sign at
each intersection. Repeated updates converge geometrically to a
unique fixed point, since successive differences form a summable
geometric bound. The radii and angles together give the physical
equation $1-z_{i+1}=A(z_i)$.

In the product topology the graph of the solution is closed in a
compact product of finite symbol spaces and closed intervals.
Indeed each constraint uses only neighbouring entries, with arguments
continuous there. Projection to the code is a continuous bijection
from compact to Hausdorff, hence its inverse is continuous.
Evaluation at time zero is injective because $T$ is invertible and
the disjoint boxes and nonzero heights recover every symbol.
This gives the claimed conjugacy. For a periodic orbit, nearby fixed
points of the same iterate keep its signs and lie inside the same
boxes for the whole period by continuity. Their integer windings
agree by continuity as well. Uniqueness proves isolation.

## How many records survive?

At the stated finite width,

$$
 2^p\operatorname{tr}(H_{N-2}^p)\ \le\ R_p(N,h)\ \le\
 2^p\operatorname{tr}(H_{N+2}^p).                              \tag{3}
$$

The lower count is exact on the subsystem and also bounds $Z_p$
from below. A diagonal entry of a matrix power counts walks back
to the first label. The $p$ independent side choices contribute
$2^p$. For the upper bound $|j_i-Nx_i|<1$ holds also at zero.
Hence $0\le j_i\le N$ and $j_i+j_{i-1}\le N+1$ by (1).
Adding one to each label embeds the records in the larger graph.
This upper bound holds at every width. It bounds records, without
any count of how many points occupy a record.

For $N=8$, $h=2^{-21}$, the graph has 21 ordered adjacent pairs.
The physical word fixes exactly $4\cdot21=84$ points on the
subsystem. The plate shows the 42 with matching side labels at
$z_0,z_1$. The physical point between the two blocks is $1-z_1$.
The highlighted orbit has labels $(1,+),(4,+)$ under $T$.
With opposite signs, taking $(1,+),(4,-)$ preserves the windings
and changes that intermediate side. Reading only windings forgets
a binary choice at every step.

### A joint limit with no prescribed rate

Fix $p\ge1$. As $N\to\infty$ and $h\to0^+$ independently,

$$
 \frac{R_p(N,h)}{(2N)^p}\ \longrightarrow\
 V_p=\int_{[0,1]^p}\prod_{i\bmod p}[x_i+x_{i+1}<1]\,d^px,
 \qquad
 \liminf\frac{Z_p(N,h)}{(2N)^p}\ge V_p .                       \tag{4}
$$

For the lower bound take grid centres $(j_i/N)$ with coordinates
in $[\delta,1-\delta]$ and adjacent sums at most $1-\delta$.
On boxes of radius $1/N$, for large $N$ one can halve the margins.
Then $\ell,\ell'$ are bounded by constants depending only on
$\delta$, and $\ell_i+\ell_{i-1}\ge2\delta$. By (1),
$Y^2$ is between positive multiples of $h$. The angles and their
first derivatives are $O_\delta(\sqrt h)$, uniformly over the
boxes. Thus (2) contracts there for small $h$ and large $N$,
including when $p=1$ or $2$ repeats a variable. Each choice of signs
gives one isolated point. Every point with that record lies in
the box by $|j_i-Nx_i|<1$, giving uniqueness for these records.
The normalized grid count tends to the inner volume. Let
$\delta\downarrow0$. The excluded cube faces and equality
hyperplanes have zero volume.

For the upper bound use the right side of (3). On a mesh with $m$
cells per axis, index cells from 1. The inner adjacency test is
$a+b\le m$, the outer test $a+b\le m+1$. The inner matrix is
$H_{m-1}$ padded by one zero row and column. Up to null faces,

$$
 \frac{\operatorname{tr}(H_{m-1}^p)}{m^p}\le V_p\le
 \frac{\operatorname{tr}(H_m^p)}{m^p},\qquad
 \frac{\operatorname{tr}(H_m^p)-\operatorname{tr}(H_{m-1}^p)}{m^p}
 \le\frac pm .                                                 \tag{5}
$$

Take the empty trace to be zero. An uncertain edge fixes the
second cell given the first and leaves at most $m^{p-1}$ tuples.
For $p=1$ there is at most one uncertain diagonal cell.
Taking $m=N+2$ proves the upper bound in (4). At the narrower
finite widths of (3), apply (5) with $m=N-1$ to the lower count
and $m=N+2$ to the upper count. The factors $(m/N)^p$ differ
from one by $O_p(1/N)$, giving that order of normalized record error.
The mesh bounds themselves concern $V_p$, independent of any choice
of physical width.

### Conditional passage to isolated points

A sufficient external input is a bound $b_p$, uniform in $N,h$ and
the labels, on isolated solutions with a given vector of floors
$d_i=\lfloor Nx_i\rfloor$. This follows from o-minimality of the
real field with restricted analytic functions and exponential,
and cell decomposition. [Van den Dries and Miller](https://doi.org/10.1007/BF02758635)

Treat $N,h,d_0,\ldots,d_{p-1}$ as real parameters with $h>0$. Put
$r_i=Nx_h(|z_i|)-d_i$ and impose $0\le r_i<1$ together with
$1-z_{i+1}=e^{2\pi i r_i}z_i$ in Cartesian coordinates. Only sine
and cosine restricted to a compact interval occur. This is one
definable family. A finite cylindrical cell decomposition with
parameters first cuts each fibre into at most the same finite number
of connected cells. Each isolated point supplies a singleton cell.
The initial site determines the tuple for the integer labels, so
an isolated fixed point is isolated in its fibre.

In the inner grid boxes uniqueness is already known. Outside them,
the floor vector divided by $N$ is within $1/N$ of the normalized
winding vector and lies in the closed feasible polytope. It must
be in a collar of its boundary of thickness $O(\delta+1/N)$.
The number of such floor vectors divided by $N^p$ vanishes as
$N\to\infty$ then $\delta\downarrow0$. With the bound $b_p$
this proves (4) with $Z_p$ in place of $R_p$ and a limit in
place of the lower limit. This last upper bound depends on the
external input. No nonisolated component is counted.

## From a finite matrix to arithmetic

The integral and the arithmetic evaluation are classical.
[Elkies, §§3–4](https://arxiv.org/pdf/math/0101168#page=7)
works on an interval of length $\pi/2$. The new step here is to
obtain the unit-interval kernel by measuring actual disk trajectories.
One can do the entire moment evaluation using finite matrices.

For $0\le j<M$ put $\theta_j=(2j+1)\pi/(4M+2)$.
The vector with entries $\cos((2a-1)\theta_j)$ has eigenvalue
$\lambda_j=(-1)^j/(2\sin\theta_j)$ under $H_M$. Indeed summing
the first $M+1-a$ cosines gives
$\sin(2(M+1-a)\theta_j)/(2\sin\theta_j)$, and
$(2M+1)\theta_j=(2j+1)\pi/2$. The magnitudes decrease strictly,
so this accounts for the whole spectrum. For $p\ge2$, (5) gives

$$
 V_p=\lim_{M\to\infty}\sum_{j<M}(\lambda_j/M)^p
 =\sum_{j\ge0}\left(\frac{2(-1)^j}{\pi(2j+1)}\right)^p
 =\left(\frac2\pi\right)^p
 \begin{cases}
 (1-2^{-p})\zeta(p)&p\text{ even},\\
 L(p,\chi_4)&p\text{ odd}.
 \end{cases}                                                    \tag{6}
$$

The tail is uniformly summable since $\sin\theta\ge2\theta/\pi$
here and $|\lambda_j|/M\le3/(2(2j+1))$. The character $\chi_4$
is zero on evens and alternates $+1,-1$ on successive positive
odds. For $p=1$ the interval has length $1/2$. This agrees with
the conditional series by integrating the finite geometric sums
for $1/(1+t^2)$ from zero to one, whose integrated remainder tends
to zero. There is no trace-class claim for degree one.

Equivalently the operator is $Kf(x)=\int_0^{1-x} f(y)\,dy$.
Direct integration gives the eigenfunctions
$\sqrt2\cos((j+1/2)\pi x)$ with eigenvalues
$\mu_j=2(-1)^j/(\pi(2j+1))$. Completeness follows from the ordinary
Fourier basis by extending evenly about zero, oddly about one and
periodically with period four. Only odd cosine frequencies remain.
For $\Re s>1$, summing $|(\pi/2)\mu_j|^s$ gives the odd part
of zeta. Inserting $\operatorname{sgn}(\mu_j)$ gives Dirichlet
beta. By the [periodic continuation theorem](holonomy-periodic-series.md)
the first continues along paths avoiding one, with residue $1/2$
there, and the second is entire. These spectral signs arise from
reflection in $K$. The spin signs below have a different origin.
The disk word samples even powers. Odd powers involve $T$.
The nonzero spectrum consists of scaled reciprocals. Zero is their
limit point. There is no conclusion about the location of zeta zeros.

### Exact fractions and a formal determinant

Let $C_j$ be the volume for a chain of $j$ variables with the
same constraints and no closing edge, $C_0=1$. In a cycle of
length $p\ge2$, choose its unique smallest coordinate $t$, ignoring
null ties. All others lie in $[t,1-t]$ since each has a neighbour
at least $t$. Delete the minimum and rescale that interval to
$[0,1]$. The surviving constraints give a chain, so

$$
 V_p=p C_{p-1}\int_0^{1/2}(1-2t)^{p-1}\,dt
     =\frac{C_{p-1}}2=\frac{E_{p-1}}{2(p-1)!}.
$$

This includes $V_1$ by inspection. Reflecting every second chain
coordinate about $1/2$ gives alternating inequalities. Each strict
rank ordering occupies $1/j!$ of the cube, so $E_j$ counts
alternating permutations, with $E_0=1$. The first six volumes
are $1/2,1/2,1/4,1/6,5/48,1/15$.

For $|z|<1$ set $f(x)=\sum_{j\ge0}z^j K^j1(x)$, a uniformly
convergent series with $f=1+zKf$. Hence $f'=-zf(1-x)$,
$f''=-z^2 f$, $f(1)=1$, $f'(0)=-z$. Solving gives
$\sum C_jz^j=f(0)=(1+\sin z)/\cos z$.
Therefore $\sum_{p\ge1}V_p z^{p-1}=f(0)/2$ is the negative
logarithmic derivative of $\cos(z/2)-\sin(z/2)$. At constant
term one this yields

$$
 \exp\left(-\sum_{p\ge1}V_p z^p/p\right)
 =\cos(z/2)-\sin(z/2).
$$

Multiplying by the same expression at $-z$ gives $\cos z$ for
the even moments with variable $z^2$. Substituting normalized
record counts for $V_p$ converges coefficient by coefficient.
Only finitely many fixed periods enter each coefficient.

### Record entropy

Count length-$p$ records with or without a closing edge. In the
subsystem all allowed paths extend in both directions via label 1.
The count has exponential rate $2\lambda_0$ by the spectrum
above, since the top eigenvector is strictly positive and every
other eigenvalue has smaller modulus. The same upper comparison
with $H_{N+2}$ works for arbitrary paths by the adjacency bound.
At the finite widths of (3), the upper and lower logarithmic
growth rates per half-step are both $\log(4N/\pi)+O(1/N)$.
For ordinary noncyclic records the limit exists by subadditivity.
On a finite-alphabet shift, fixing a bounded number of extra
symbols at each end suffices to keep paths close for $p$ steps,
and a difference in the central $p$ symbols separates them.
The conjugacy thus gives topological entropy
$2\log\csc(\pi/(4N-6))$ per physical word on the selected set.

## What the shortest-turn spin lift changes

Compare each **powered disk block** continuously lifted through its
actual angle with the lift following the shortest angle to the same
endpoint. One extra full turn contributes $-1$. Ignore the auxiliary
exchange. Within the subsystem $|Nx_i-j_i|<1/4$, so this sign is
$(-1)^{j_i}$ with no ties. Write

$$
 D_{aa}=(-1)^a,\qquad L_M=DH_M .
$$

The signed marked count is $2^p\operatorname{tr}(L_M^p)$.
The side matrix is all ones of size two with eigenvalues 2 and 0.
Thus the nonzero transfer spectrum is that of $2L_M$. For example
$N=8$ gives signed count $-12$ at $p=2$, compared with $84$
unsigned. On compact inner grids in (4) the angle differences also
stay below $1/4$ for small $h$. Holding all but one label fixed
leaves an integer interval. Alternating along it leaves at most
one unit in modulus. The normalized signed sum tends to zero
there and hence on all records, choosing one representative per
record and either sign at ambiguous cases in the collar. For the
sum over all isolated points the same conclusion needs $b_p$.

### A finite determinant and the signed growth rate

For $S$ the superdiagonal shift and $e_1$ the first unit vector,

$$
 L_M^{-2}=(-1)^{M+1}B_M,\qquad B_M=e_1e_1^*+S-S^\top.
$$

Indeed $H_M^{-1}(a,b)=[a+b=M+1]-[a+b=M+2]$ by differencing
successive partial sums. With $J$ reversal this is $(I-S^\top)J$.
Now $JD=(-1)^{M+1}DJ$, $JS^\top J=S$, $DS=-SD$ and
$S^\top S=I-e_1e_1^*$. Squaring $(I-S^\top)JD$ gives the identity.

Set $P_M(t)=\det(B_M+tI)$. Last-row expansion gives
$P_0=1$, $P_1=1+t$, $P_M=tP_{M-1}+P_{M-2}$.
Thus $P_M(0)=1$ and $\det(I-zL_M^2)=P_M((-1)^M z)$.
Solving the recurrence with roots $e^a,-e^{-a}$ gives

$$
 P_M(2\sinh a)=
 \frac{(e^a+1)e^{Ma}+(-1)^M(e^{-a}-1)e^{-Ma}}{2\cosh a}.
                                                               \tag{7}
$$

At $t=z/M$ this tends locally uniformly to $e^{z/2}$ since
$a=\operatorname{arsinh}(t/2)=t/2+O(t^3)$ near zero. To locate
the closest zero write $P=2M+1$. Near zero (7) vanishes exactly if

$$
 e^{Pa}=(-1)^M\tanh(a/2).
$$

For small $a$ this implies $e^{-P|a|}\le C|a|$, hence
$P|a|\ge(1-o(1))\log M$. Indeed $P|a|\le(1-\epsilon)\log M$
would require $M^{-1+\epsilon}\le C\log M/P$.

For a matching zero put $u=-Pa$, $H=\log(2P)$, and take
$\theta=0$ for odd $M$, $\pi$ for even $M$. On the closed disk
of radius one about $H-\log H+i\theta$ use principal logarithms in

$$
 u\longmapsto H-\log u+i\theta-
 \log\left(\frac{\tanh(u/(2P))}{u/(2P)}\right).
$$

Here $\log u=\log H+O(\log H/H)$ and the last logarithm is
$O(H^2/P^2)$ uniformly, with derivative $O(H/P^2)$. Thus for
large $M$ this maps the disk into itself with derivative
$O(1/H)$. Exponentiating its fixed point equation gives the
required zero. This proves the minimum root modulus in $t$
is asymptotic to $2\log M/P\sim(\log M)/M$, since all small
$t$ have the local inverse $a$ used above. Consequently

$$
 2\rho(L_M)\sim2\sqrt{M/\log M},
 \qquad 2\rho(H_M)\sim4M/\pi .
$$

These are spectral radii of the transfers on the selected set.
Cancellations can still occur at individual periods.

### At fixed even period

One can also extract the leading cancellation at every fixed
physical period $k$. Direct summation gives
$\operatorname{tr}(L_M^2)=(-1)^{M+1}\lceil M/2\rceil$.
For each fixed $k\ge2$,

$$
 \operatorname{tr}(L_M^{2k})=
 (-1)^{(M+1)(k+1)}\frac{k M^{k-1}}{4(k-1)!}
 +O_k(M^{k-2}).                                                \tag{8}
$$

In fact this trace is polynomial in $M$ on each parity. Factor
(7) to obtain

$$
 \log P_M(t)=
 (M+1/2)a+\log\frac{\cosh(a/2)}{\cosh a}
 +\log(1-(-1)^M\tanh(a/2)e^{-Pa}).
$$

Take $[t^k]$ with $a=\operatorname{arsinh}(t/2)$. The first two
terms have degree at most one in $M$, with zero linear contribution
at $k=2$. In the last logarithm the power $r$ of
$\tanh(a/2)e^{-Pa}$ starts at degree $r$ in $t$ and contributes
degree at most $k-r$ in $M$. The top term comes solely from
$-(-1)^M(t/4)e^{-Mt}$, giving
$-(-1)^M(-M)^{k-1}/(4(k-1)!)$. Multiply by $-k(-1)^{Mk}$
from $\log\det(I-zL_M^2)$ to get (8). This fixed-period result
and the spectral-radius estimate take different limits.

## Other twist profiles and the geometric transfer

For two fixed profiles $f,g$ in turns, take $n$ twists about zero
then $m$ about one. Assume they are bounded and continuous, smooth
and strictly monotone with nonzero derivatives at positive radii.
Let $I,J$ be the open ranges there and $a,b$ the inverse functions.
The rectangular kernel is

$$
 W(u,v)=[|a(u)-b(v)|<1<a(u)+b(v)] .
$$

Record at each block the winding defined from principal arguments
about its own centre and the side of its input, using the floor
at a centre. For $k$ words closed up, divide the number of marked
records by $(4nm)^k$. As $\min(n,m)\to\infty$ this converges to

$$
 \int_{I^k\times J^k}\prod_{j\bmod k}
 W(u_j,v_j)W(u_{j+1},v_j)\,d^ku\,d^kv
 =\operatorname{tr}((WW^*)^k).
$$

Indeed the $2k$ endpoints lie at successive circle intersections.
For example, a turn about zero uses the incoming radii $(a(u_j),b(v_{j-1}))$
and outgoing radii $(a(u_j),b(v_j))$. Each pair and the specified side
determine its point. On any closed box of strict intersections within
the open ranges, the chosen points lie off the real axis. The principal
angles are smooth there and have bounded first derivatives on a
slightly larger box.
For each alternating grid coordinate $t_i$ the update is the recorded
integer plus outgoing minus incoming angle, divided by $n$ or $m$.
The angle difference has modulus less than one. Thus the closed box
of one mesh radius about each inner grid point maps into itself and
contracts in the supremum norm for large powers. This accounts for
$2^{2k}$ side lists. Away from the range ends and the contact
hypersurfaces, exterior boxes cannot occur by circle geometry.
Each contact fixes one radius given the other, with at most two
choices at a difference contact. The contact sets are null by
strict monotonicity and slicing. They are closed relative to the
open ranges, so their union with the range faces is compact and
null. Cover this union by finitely many boxes of arbitrarily small
total volume, then enlarge by one mesh in each coordinate to
bound the remaining records. The integral identity follows by
multiplying kernels and pairing two square-integrable factors.
For isolated counts the same external argument applies if both
profiles including their centre values are definable in the structure
above, with $n,m$ as parameters and only the residual phases in
the trigonometric functions.

Shortest-turn ties have zero volume on each side list. With more
than one word, a tie reflects the incoming point through the current
centre and fixes the following radius once the preceding and current
radii are fixed. With one word the adjacent radii coincide as variables,
so the incoming point and its reflection must be equidistant from the
opposite centre. The incoming displacement from the current centre is
then perpendicular to the line of centres. The Pythagorean theorem
determines the opposite radius from the current radius. In either case
strict monotonicity leaves at most one value of the corresponding
profile coordinate in each slice.

On the strict intersection region the tie loci are relatively closed
by continuity of the incoming and outgoing points. For each side list,
use finitely many disjoint grid boxes with closures in the strict region
away from ties, covering all but arbitrarily small feasible volume.
On each box the principal angle difference stays in one shortest-turn
branch, so the spin sign is a fixed multiplier times the parity of the
total winding. On each slice along one grid coordinate the alternating
sum is bounded by one. Dividing by the mesh count in that coordinate
makes its contribution vanish. The remaining records have arbitrarily
small normalized count by the same boundary estimate, with any choice
of sign at ties or centres. Thus the normalized signed counts, using
one representative per record, tend to zero. For definable profiles the
uniform finiteness bound gives the same limit for isolated points.
The formal determinant built from the normalized signed counts tends
coefficientwise to one. For the unsigned series the limiting logarithm is
$-\sum_{k\ge1}\operatorname{tr}((WW^*)^k)z^k/k$.

## What the change of observable keeps

The following links distinguish deductions in this model from
questions for the other disk models.

| Direction | Consequence or test |
| --- | --- |
| 1. [Quasicrystals](walls-zoom-boundary.md) | The line $x+y=1$ costs zero limiting volume. Test boundary choices on the finite lattice by the exact trace difference in (5), before comparing with singular zoom rules. |
| 2. [Boundary scans](walls-scan.md) | The side label selects a circle-intersection branch at each site. On the selected boxes the distance to the real axis is at least $\sqrt{h/(2N)}$. Measure which side readings survive errors larger than that guarantee. |
| 3. [Tensor geometry](tensor-annulus-gram.md) | The normalized amplitude matrix $H_M/\sqrt{\operatorname{tr}H_M^2}$ has squared Schmidt weights $\lambda_j^2/\operatorname{tr}H_M^2$ by symmetry. They tend to $8/(\pi^2(2j+1)^2)$. A Gram measurement loses the eigenvalue signs. |
| 4. [Quantum recovery](physics-qubit-recovery.md) | At a fixed winding cycle the $2^p$ side choices form a full separate register in the orthonormal record model. Test erasure of one side on encoded superpositions. Distinct physical sites alone give no coherent preparation or decoder. |
| 5. [Regional observables](physics-simplex-adjoint.md) | In that register, every observable acting only on windings compresses to a scalar on a fixed winding fibre. Test both a side detector and its adjoint after replacing exact labels by overlapping spatial readings. |
| 6. [Spin](walls-spin-propagation.md) | The sign in (8) follows the parity of the actual turns. The compact triangle kernel acts on the radial recording. A sharp spatial action has different hypotheses and acts on a different space. |
| 7. [Spectra](physics-phase-compression.md) | The odd coefficients in (6) come from geometry without prescribing a return clock. A separate choice of preparation or compression could introduce additional factors. Compare the full trace with a single-state measurement. |
| 8. [Smoothing](smoothing-tuples.md) | Density when the word may vary is compatible with the compact subsystem of this one word. Try to bound the multiplicities near tangency by elementary means. |
| 9. [Algebraicity](critical-mixed-frame-gap.md) | Every finite transfer here has an integral characteristic polynomial. Its normalized leading eigenvalue tends to $2/\pi$. Algebraicity of the finite data alone cannot settle an unrelated hard threshold. |
| 10. [Continuation](holonomy-branch-detector.md) | The two periodic series have different means and path domains. Neither distinguishes two continued branches of the same germ. Test branch-sensitive measurements separately. |

## Reproduction and limits of the experiment

From the project root run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/TangentSpectrum.lean --check
```

The [script](../../scripts/physics/TangentSpectrum.lean) uses only `Std`.
It compares the generated SVG byte for byte. Omit `--check` to write it.
Integer calculations insert a final rank in an alternating permutation
and compute matrix powers by reversed partial sums. They check (5) by
cross multiplication for $1\le p\le18$ at 16 mesh sizes from 1 to 97
(288 brackets), 144 signed even traces against the polynomial recurrence
and 80 leading coefficients by stride-two differences. For $M=6$
the first four traces are $3,21,69,301$ unsigned and $-1,-3,5,-3$
signed, before the side factor.

Numerically, the program solves (2) with 16 simultaneous updates for
all 84 marked two-step codes at $N=8$ and four more codes with
$N=3,5,6,7$. For $(1,+),(2,+)$ the starting point at $N=5$ has
$10^6(z_0-1/2)\approx0.958184+1323.434425i$.
At $N=8$ it gives $0.202073+852.117804i$. To retain precision
it stores the horizontal displacement from $1/2$, evaluates the
logistic exponent from that displacement and uses
$\cos a-1=-2\sin^2(a/2)$. At each marked site it checks the side,
box and winding, applies $A$ and then $B$ directly, recomputing the
second radius from the actual first image. On the sample run the
largest coordinate errors against $1-z_{i+1}$ and $z_{i+2}$
were below $3.5\cdot10^{-15}$ and $6.8\cdot10^{-11}$.
The checks require errors below $10^{-12}$ and $10^{-8}$ respectively.
Each replay restarts at a solved site after two blocks. These are
floating-point residuals, with no certified error enclosure or
long-orbit stability assertion. The contraction proves existence.
