# Independent review of logistic monodromy, primitive memory and edge recovery

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The three interfaces are available through
[TDCSG.Continuation](../../TDCSG/Continuation.lean),
[TDCSG.Physics](../../TDCSG/Physics.lean) and
[TDCSG.Smoothing](../../TDCSG/Smoothing.lean).
Lean checks the logistic power-cover and residue identities, the two
primitive memory capacities and the deterministic radial moment
estimates. Written arguments identify the primitive character span,
classify the partial coordinate detectors described below and obtain
radial measurements from random prefix pictures.

## The logistic cover

Use the normalized squared-distance reading on the real bisector
marking, with positive excess $u$. The two squared distances equal
$R^2+u$ because the marking's offset is perpendicular to the line of
centers. The odds $x=e^{-u}$ give a nonzero interior root of $w=x^N$,
and the observable is $U(x)=x/(1+x)$. The continuous path of inverse
elements is on this power cover. Its regularity uses both $x\ne0$
and $N>0$. Transport with upstairs angle $2\pi j/N$ multiplies
Taylor coefficient $n$ by $E(jn)$, where $E(j)=e^{2\pi i j/N}$.
The shifted angle $\pi+2\pi j/N$ ends over $(-x)^N$. For odd $N$
this is a different basepoint. The inverse-coordinate equality test
and uniqueness of continuation along a common base path justify
the germ identifications. The full upper root motion is on the
chosen cover of the odds coordinate.

The sign convention puts the pole of branch $j$ at $E(j)$. Its
geometric coefficients are $E(-jn)$ for $n\ge1$, from
$-U(-E(-j)x)$. Thus the mean of the positively twisted table is
$R_j=N^{-1}\sum_a E(ja)c(a)$. Independently, under $x=E(j)z$ only
branch $j$ survives multiplication by $1-z$ and passage to $z=1$.
The additional factor in the exponential coordinate is
$u/(1-e^{-u})\to1$. The Dirichlet residue uses the ordinary series
on $\Re s>1$. The exact obstruction to a path through $s=1$ is
the nonzero mean, including at interior times. The agreement of
residues requires no Mellin identity.

Omitting a branch with nonzero residue makes every polynomial
in the retained unit-phase probes analytic at its pole. The identity
theorem propagates equality near the marking throughout the disk,
so this contradicts the pole limit. The linear synthesis attains the
bound. A primitive character has unit support in the residue list,
with a nonzero coefficient at one by finite Fourier inversion.
For a loop-only degree $D$ the available phase at that pole must
satisfy $E(Dj)=(-1)^D$. If $D$ were odd, twisting would negate the
character, and therefore its residue at $1+D$ would be nonzero.
But $E(D(1+D))=1$ forces $D=0\bmod N$ since $1+D$ is a unit.
This contradicts $E(D)=-1$. Even $D$ works exactly when $N\mid D$.
The modulo-three client exhibits degree six, and the modulo-four
projective half-turn checks the distinct question of ray return.
The germ orbit dimension follows from Taylor support. For example,
a constant nonzero table has orbit dimension $N$ but needs one
synthesis branch.
[Proof and scope](holonomy-thermal-cover.md)

## Primitive input and the three labels

Write $N=5n=5^{e+2}$ and $m=4\cdot5^e$. The coefficient indexing
$(j,a)\mapsto a+nj$ runs over the units once. At each nonunit
frequency $5k$, the negative-sign Fourier transform is the
modulus-$n$ transform of the fibre sums
$\sum_j x_{a+nj}$, extended by zero off the units modulo $n$.
Finite Fourier inversion makes vanishing at all $5k$ equivalent
to vanishing of each sum. The thermal residue transform has
positive sign, and changing the frequency to its negative
preserves the set of nonunits. The two support tests therefore
agree. For the written character bridge, averaging each coset
of the reduction kernel is the projection onto those characters
that factor modulo $n$. All proper divisors of $N$ divide $n$,
so its kernel is precisely the span of the primitive characters.

In the gauged five-mode basis the turn is an isometric shift,
with $\Omega$ on the wrap from mode four to mode zero. Readability
requires orthonormal joint outputs and thus preserves all message
matrix units. Three translates of the code give an orthogonal
projection $Q$. The trace from rows 1, 3 and 4 counts every
nonconstant input row twice. At equality $2d=3m$, saturation forces
all off-diagonal blocks of these rows of $Q$ to vanish. Comparing
their diagonal blocks and using the absence of antipodal wrap
phases yields $P_{11}=I/2$ for the code projection $P$. The other
entries in its first row of blocks vanish, contradicting
$P^2=P$. The lower bound uses the isotropic space twice in modes
one and four and its perpendicular complement in mode two.
The five-root seed identity is $-3-1+4=0$. The lift through all
five auxiliary modes sends the isotropic dimension $r$ to
$2m+r$, preserving $m/2-r=1$.

Norm loss at one turn is the squared norm of input mode four.
At two turns it is that of mode three. The zero-turn label
fixes normalization in the projected joint test. If mode four
vanishes, the compression equations make the sum of rows one,
two and three isometric into a space of dimension $m$. Thus any
coherent gain must lose a one-turn component upon projection.
The optimal construction has mode three zero, so all its
two-turn outputs can stay primitive. This gives full capacities
5, 29 and 149 at conductors 25, 125 and 625, and projected
capacities 4, 20 and 100.

For partial coherent access, the kernel of $B_4$ gives $d\le m+r$
when the accessible constant-mode space $K$ has dimension $r$.
One can choose $K$ to attain $m+\min(r,m/2-1)$. In the fixed-$K$
saturation argument, the first block $U(z)$ is a square isometry
on the unit circle. The mixed block $U(z)^*V(z)$ has just its
$-2$ and $3$ coefficients, linked by the two-turn equation.
Comparing coefficients after multiplication by $U(z)$ makes
$\operatorname{ran}B_4$ isotropic, which is equivalent to
$K\perp\Omega K$ at saturation.

I checked the written extension for up to three fixed coordinate
directions using the row polynomial at the five roots of
$z^5=\lambda$. In the three-coordinate semicircle case, use
the middle phase for $\lambda$, so only the two extremes appear
in the correction. The block $Q_{11}$ supplies $X+Y\le I$.
Averaging the determinants keeps the constant quadratic term
$|\operatorname{tr}D|^2-\operatorname{tr}(D^*D)$ and the
nonnegative quartic term $|\det C|^2\det(WW^*)$. The chord bound
$\operatorname{tr}(D^*D)\le|\mu_1-\mu_2|^2/4<1$ follows from
the half-angle sign and $0\le X\le I$. The averaged determinant
is positive, contradicting dimension greater than $m$.
At 125 the phases of $1,6,12$ modulo 25 span $22\pi/25$ and
the capacity is twenty. For a surrounding triple, removing
one row of $\Omega B_4$ costs at most one message dimension
and the two-coordinate determinant test then applies. The
balanced line attains $m+1$. The coordinate arguments need
only support of $B_4$ for their upper bounds. This includes the
real-part cluster criterion, where the unrestricted three
modes of a fibre without mode four give eigenvalues $2,-1,-1$.
These partial-detector results are written. Access to one
residue provides one complex linear reading, whereas the
decoder uses coherent access to the specified coefficient space.
[Proof and coordinate tests](physics-primitive-readout.md)

## From a random prefix to its outer envelope

All length units can be physical. After dividing by separation
$d$, rates become $\alpha d^2,\beta d^2$ and the computed
squared-radius amplitude is converted back by $d^2$. The beta
factor in $A$ comes from integrating the fast field's tail.
The baseline uses the actual inverse slow tail, so its
asymptotic error cannot conceal the much smaller disturbance.
At level $m_n$, the edge has a signed disturbance of amplitude
$A=n^{-(\beta-\alpha)/(2\beta)+o(1)}$. It is narrower in angle
as the radius increases.

Put $k=\lfloor m_n\rfloor$. On the exterior collar, a slow letter
changes $u$ through the fast potential only. Its first and second
changes have orders $O_*(e^{-\beta k})$ and
$O_*(e^{-(\alpha+\beta)k})$. The fast letter's corresponding
orders are $O_*(e^{-\beta k})$ and $O_*(e^{-2\beta k})$.
Weighted first changes cancel by tangency. Over
$L=\lceil Ce^{\alpha k}\rceil$ steps the predictable level drift
is $O_*(e^{-\beta k})$. Azuma at tolerance
$\tau_k=e^{-(\beta-3\alpha/4)k}$ gives exponent at least
$e^{\alpha k/2-O(\sqrt k)}$. The angular drift is of order
$e^{-\alpha k}$ with the slow orientation and supplies more
than $4\pi$ for fixed sufficiently large $C$. The union bound
is over deterministic starts, with conditional estimates for
those in the collar. It remains summable through
$\lfloor e^{3\beta k}\rfloor$ starts.

If the largest level occurs by step $n-L$, the window can
start at that point. For a later maximum, start $L$ steps before
it and use the window ending at it. The start cannot exceed
$k+2$ by maximality. If the start were below $k-1$, the first
entrance above $k-1$ would have overshoot $o(1)$ by the high-level
one-letter bound. Starts on a fixed compact have bounded images,
so they cannot bypass this collar for large $k$. The simultaneous
window estimate at the entrance rules out reaching $k$ within
the remaining steps. In the valid backward window every level
is within $2\tau_k$ of the terminal level. The exponent gap
$\alpha/4$ makes this error small even relative to the minimum
angular disturbance. The simultaneous bound holds at every eligible deterministic start,
so both windows can be chosen after inspecting the prefix.

The finite fit keeps the sectors based at the box center while
testing trial centers. At any trial center within unit distance
of the true center, a sector maximizer must have true radius
at least $r-O(1)$ by the near-level competitor in that sector.
The angle mismatch at the sector midpoint is
$O((|c_n-z_0|+\varepsilon)/r+1/K)$ for a measured box center
$c_n$ and point displacement at most $\varepsilon$.
The derivative of the *normalized* radial bump is $O(\sqrt r)$,
so rebinning costs $o(A)$ in the disturbance. The affine error
costs $o(r|c'-z_0|)$ at trial center $c'$. Coverage comes from
sampled vertices. Their unwrapped angle about the shifted
center differs by $O((|c_n-z_0|+\varepsilon)/r)$, and gaps
remain below a bin width. The envelope uses those vertices directly.
The deterministic first-moment update then contracts the
scaled center error up to a bias of order $A$ times the mean
bump, which tends to zero relative to $A$. The resulting
baseline and peak recover the parameters using successive
exact limits with the horizon supplied.

Point displacement adds $O(r\varepsilon)$ to the squared
envelope error, so $\varepsilon=o(A/r)$ suffices. Opposite
displaced contours share a circular observation at length
error asymptotic to $A/(2r)$, even with known direction and
baseline. This lower bound is for outer radial data. A numerical
trajectory generator must control its accumulated position error
to use the point-displacement estimate. Identical finite exact
pictures can also arise from different tails if the fields
agree on every squared radius queried by the word. This is a
separate finite-data obstruction over the stated class of profiles.
[Radial proof and experiment](smoothing-edge-recovery.md)

## Replay and integration

I rebuilt the aggregate library, all 23 example modules and
the edge downstream check. The aggregate build reported existing
unused-tactic warnings in the order-eight and order-twelve modules.
The test driver passed 4,654 self-tests and all 16 animation checks.
The two proof scripts elaborated. The interpreted edge replay
matched the native replay byte for byte with
`-O3 -ffp-contract=off -fno-builtin-sin -fno-builtin-cos`.

A separate binary64 implementation reproduced the two plate
prefixes and both controlled signed cases to the printed
precision. The plate prefixes reached the same largest level
at step 7,492 and did not recover the sign or ray. At squared
baseline about 25.81, the controlled residuals were
$+0.0002533$ and $-0.0002617$, both within $0.870^\circ$ of
the ray. The $10^{-5}$ grid retained both readings, while the
$10^{-3}$ grid reversed the positive reading and displaced
the rays. A contour control used 4,096 uniformly spaced rays,
slow-tail baselines $25.81,45,65$, bisection of the implicit
level and the same ten-bin fit. The peak divided by the leading
amplitude was about $0.356,0.401,0.454$. Thus substantial finite
bias exists even on the implicit contour without trajectory
level variation. In the case with predicted $\log A\approx-61.98$,
the independent computation selected a different ray at a
residual of order $10^{-13}$. The predicted signal is below
the experiment's position resolution.

Fresh clients imported each topic and the aggregate. All 231
public declarations in the 14 defining modules passed
`#check` and aggregate `#print axioms` tests. The independent
export contained all 168 theorem and 60 definition roots, and one
inductive type with its constructor and recursor. The
340,441,837-byte export in format 3.1.0 contained 39,075 theorem
names, 10,176 definitions,
961 inductive types, 1,049 constructors and 963 recursors.
The default Lean kernel accepted it from an empty environment.
The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. Use the
[replay recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this defining-module selector.

```lean
  let selected (m : Name) :=
    m.toString.startsWith "TDCSG.Continuation.ThermalCover" ||
    m.toString.startsWith "TDCSG.Physics.PrimitiveReadout" ||
    m == `TDCSG.Smoothing.EdgeRecovery
```

The next shared experimental test uses one fixed phase table and
the same controlled loops for both a reconstructed logistic germ
and the primitive detector, with explicit error on the extracted
coefficient amplitudes. For the radial instrument the corresponding
control uses a class of specified returning words and checks angular
coverage and point error separately from the implicit contour fit.
