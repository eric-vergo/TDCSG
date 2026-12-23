# First outer entry for competing radial twists

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A strict guard circle distinguishes first outer entry from the first small
positive signed potential. In the regular fold regime, a walk started
inside the outer boundary arrives within an exponentially small error of
the outer contour at its first entry. Conditional on that entry, the walk
measures the full or clipped support on its next turn. The bounds allow
moving starting laws and give no arrival-time law from a compact core.
At the loss of the forward radial barrier, the exterior and a positive
tube near cancellation can belong to the same component. Equal weighted
logistic potentials admit the same finite geometry by an exact shift of
the fast parameter.

**Formal coverage.** Lean proves the axis comparison, separation of
connected sets by a guard, the pathwise radial brackets and the
[clipped ratio inequality](../../TDCSG/Smoothing/OuterEntry.lean),
the [exact logistic level identity](../../TDCSG/Smoothing/OuterEntryLogistic.lean)
and the [finite pulse replay and recovery implication](../../TDCSG/Smoothing/OuterEntryPulse.lean).
The [downstream checks](../../TDCSG/Smoothing/OuterEntryCheck.lean) include
a guard and an inner false hit for the same parameters. The converse
about components, entry estimates and exact angular pulse calculation
are written proofs. The [walk replay](../../scripts/smoothing/OuterEntry.lean)
uses floating-point arithmetic and fixed pseudorandom seeds.

## 1. The guard and its failure

Use separation one, coordinates $t=x^2+y^2$, $s=(x-1)^2+y^2$ and the
normalized signed potential
$$
 F=A-B,\qquad A=e^{\alpha(R^2-t)},\qquad B=e^{\beta((R-1)^2+d-s)},
 \qquad 0<\alpha<\beta.
$$
Write $r=\sqrt t$, $h=B/A$, and let $F_0(r)=F(r,0)$ for $r\ge0$.
At fixed $r$, the fast distance is smallest on the forward ray, so
$F(x,y)\ge F_0(r)$. Also
$$
 \log h=C+2\beta x-(\beta-\alpha)t,\qquad
 C=\beta((R-1)^2+d)-\alpha R^2-\beta.
$$
If this quadratic has positive maximum, the zero set of $F$ is a
circle centered at $x=\beta/(\beta-\alpha)$, and the positive region
is its exterior. Write $x_+$ for the right endpoint of that circle.
The relevant target set has $0<F\le1$.

Let $M=\max_{r\ge x_+}F_0(r)$. The maximum exists because $F_0$ is
positive just beyond $x_+$ and tends to zero at infinity. If $M>1$,
take $g>x_+$ with $F_0(g)>1$. The entire circle $r=g$ is above
target. The zero circle and its sufficiently small exterior
neighborhood lie strictly inside $g$. The continuous radius function
therefore separates the small positive tube around zero from the
unbounded part of the target set. The strict margin leaves an open annulus around the guard with no target points.

If $M\le1$, the entire forward axis beyond $x_+$ belongs to the
target set. The outer flank of the zero circle has a connected
annular tube of small positive potential since the circle is
compact and the adjacent exterior has $F>0$. This tube meets that
axis. It consequently belongs to the same path component as the
far exterior, including at $M=1$ under the closed upper test.
A first-entry definition based on this component then counts
starts next to the inner cancellation circle. This failure does
not require a jump over the guard.

In the [exact fold regime](smoothing-signed-cap.md#the-radial-fold-and-the-first-finite-corrections),
use $D_R=-\alpha R d-\log R\to D$ and rates tending to $\gamma>0$.
Here $x_+=R-O(\log R/R)$ since $\log h(R,0)=\beta d$ and the
radial derivative of $\log h$ near $R$ is $-2\gamma+o(1)$.
For $r\ge R$, $F_0<1$. Thus the fold analysis in the logarithmic
collar accounts for the whole test $M>1$. The exponentials exhibit
a strict guard for $D>1$ and a connected inner tube and exterior for
$D<1$. At $D=1$ the exact finite fold decides. In particular a
split of the Cartesian support can persist after the barrier is gone.

A quantitative bracket also works away from the fold. If
$g\ge\beta/(\beta-\alpha)$, then for $r\ge g$
$$
 \log h(x,y)-\log h(g,0)
 \le (r-g)(2\beta-(\beta-\alpha)(r+g))\le0.
$$
Given $h(g,0)\le q<1$ and $0\le g\le R$, every point outside the
guard has $A(1-q)\le F<A$. Set
$T_v=\inf\{j:t_j\ge v\}$, with an empty infimum infinite, and let
$T_{\mathrm{out}}$ be the first $0<F\le1$ sample with $t\ge g^2$.
The pathwise inequalities are
$$
 T_{R^2+\log(1-q)/\alpha} \le T_{\mathrm{out}} \le T_{R^2}.
$$
No step-size condition is needed. If $d\to-\infty$, the rates tend to
$\gamma>0$, and the offsets in the [vanishing cap](smoothing-signed-cap.md#the-vanishing-cap)
are bounded, take $g^2=R^2-1$. Then
$(1-\alpha/\beta)R^2=2R+O(1)-d$, so the ratio decreases outwards
from $g$. At $g$ the forward ratio is $q=e^{\beta d+o(1)}$,
since the log ratio changes by $O(1/R+1-\alpha/\beta)$ between
$g$ and $R$. Also $F_0(g)=e^\alpha(1-q)>1$ eventually. The squared
radius gap in the bracket is $O(e^{\beta d})$. These comparisons apply
to each bounded translate of the target with uniform errors. A clock
for the outer passage would therefore transfer localization to the
physical maximum if its upper and lower tail estimates hold for those
translates. Small-potential hits without the guard give no such transfer.

## 2. Starting laws and observation after entry

Fix $D>1$ in the fold regime. The first root on each ray lies outside
a strict guard, and the part of the target beyond that guard is the
region on or outside the outer graph. For this last assertion choose
a guard with $c=R e^{-\alpha(R^2-g^2)}$ fixed slightly above one and
$g(c)=c-\log c<D$. The prior fold proof gives a strict guard and
strict concavity of the axis-gap function, with the angular term,
as a function of the squared loss $R^2-r^2$ up to the guard. It has
one root before the guard on each ray. Beyond $r=R$ the slow
potential is at most one and $F>0$ because the guard radius is larger
than $x_+$. These facts give the claim on every ray. The same
description holds in a fixed log-level collar of the graph.

Choose the letters independently of each other and the start with
probabilities $p,q$ bounded away from zero. For the signed potential
$V=P-Q$ take angular speeds $-P'/p$ and $Q'/q$, where each prime
means the derivative with respect to the squared distance from that
letter's centre. Assume uniform exponential tails and the smooth
derivative bounds used in the
[signed-cap sampling proof](smoothing-signed-cap.md#sampling-a-regular-outer-level).
Here the geometry is assumed exact exponential, or given by the
equal-prefactor logistic identity below with the same regular collar
bounds. Normalize the unscaled target as $\eta=e^{-\alpha u}$ with
$u=R^2+O(1)$ for bounded slow offsets. Start on the inner side of the
outer graph, and condition on $T_{\mathrm{out}}<\infty$.
The following bounds are uniform over these starting laws provided
the conditioning event has positive probability.

A rotation about one changes distance to zero by at most two, by the
triangle inequality. Thus the predecessor of a first exterior hit has
radius at least $R-O(1)$. At both centers its turn is at most
$\eta e^{O(R)}$ times a polynomial in $R$. The letter arc is contained
in $r\ge R-O(1)$ and has that same displacement bound. Its endpoints
straddle the boundary, so it crosses the outer graph. The endpoint
is within $\eta e^{O(R)}$ times a polynomial of that graph. The
regular collar chart $u(z)=-\log V(z)/\alpha$ has derivatives of
polynomial size, so the level at entry differs from the target by
$\eta^{1-o(1)}$. The same conclusion holds when a time-zero part
of the starting law is already within $\eta^{1-o(1)}$ of the
outer level in this chart. A time-zero start far outside the target
already violates localization, for example at radius $2R$.

In the regular collar, level drift is $O(\operatorname{poly}(R)\eta^2)$
and mean angular drift is at least $c\eta$. The first-order
level drift vanishes because the weighted signed rotation field is
tangent to its potential. Both one-step coordinate increments are
$O(\operatorname{poly}(R)\eta)$. Apply the stopped bounded-increment
estimate to the following $\lceil C/\eta\rceil$ steps, with tolerance
$\eta^{1/4}$. The total centered variance proxy is
$O(\operatorname{poly}(R)\eta)$, and the total drift error is smaller
than the tolerance. With probability tending to one the walk stays
in the regular collar, advances through a full turn and visits it
with exponentially small angular mesh. The uniform estimate
applies at the random entry index by conditioning at each possible
finite value of that index and using the independence of future
letters. This gives support error $o_{\mathbb P}(1/R)$ conditional
on arrival. The proof of exponential concentration is the bounded
martingale difference argument of [Azuma](https://www.jstage.jst.go.jp/article/tmj1949/19/3/19_3_357/_article/-char/en).

For each fixed exponential or balanced logistic row with small
turns, arrival itself occurs almost surely. Until arrival the walk
stays in the closed disk of radius $R$, since the strict exterior
lies in the outer target. The [forward-density theorem](../smoothing.md)
applies to either sign: the two turn profiles are continuous,
injective on the positive ray and strictly between zero and half
a turn in magnitude. For every point of the closed disk a finite
word takes that point to the open set $r>R$. Continuity and
compactness give a finite set of such words covering the disk.
If $L_R$ is their maximum length and $p_*>0$ the smaller letter
probability, every block of $L_R$ letters has conditional arrival
probability at least $p_*^{L_R}$ while the walk survives. This also
gives finite rowwise mean by summing the block tail. The argument
supplies no useful quantitative dependence of $L_R$ on the target.
The conditional observation estimate applies within a finite
acquisition budget if that budget leaves room for the full turn.

Starting laws matter even with genuine opposite smooth turns. In the
exponential family put $P=e^{-\alpha t}$, $\beta=1$, and choose
$\alpha R^2=(R-1)^2-R$. For a fixed compact seed with $t=1/4$ and
$x=1/2$, put
$$
 b=(1-\alpha)/4 + \log(1-e^{-\alpha(R^2-1/4)}),\qquad
 Q=e^{b-s}.
$$
Then $P-Q=e^{-\alpha R^2}$ at that same seed in every row, while
$d=-R+b$ and its outer entry is strictly later. The speeds from
these potentials are strictly decreasing in magnitude and eventually
below a half turn, with letter weights $1/2$. Varying seeds instead
of the offset also produces false hits on a fixed compact by approaching
the left flank of the zero circle. Conversely, near a regular outer
point with positive ordinate bounded away from zero, the fast clockwise
letter leaves its own radius fixed and increases $t$. It decreases $P-Q$ strictly there.
Moving backwards by half that turn puts the start radially inside
the boundary. The first fast letter then enters, with probability
bounded away from zero. Hence a clock law with a positive scale
tending to infinity cannot hold uniformly for these moving near-entry
laws, even when the hit itself is correctly localized.

For absolutely continuous starting laws a fixed core has a different
bound. Suppose the initial planar density is bounded by $M_0$ uniformly
and the rates and offsets obey the preceding compact assumptions as
$\alpha,\beta\to\gamma$. For every fixed compact rectangle $K$, the
measure in $K$ of $0<P-Q\le\eta$ is $O_K(\eta)$. In fact $P$ is bounded
below there, and the log ratio then lies in an interval of width
$O_K(\eta)$ adjacent to zero. Its $x$ derivative
$2\beta-2(\beta-\alpha)x$ is uniformly positive on $K$.
Each radial twist preserves area, so the density bound persists
under every word and under the random mixture. A union bound through
step $N$ gives $O_K((N+1)M_0\eta)$ for any false hit in $K$.
It vanishes when $N\eta\to0$. The bound is insufficient at a putative
$\eta^{-2}$ passage clock. The deterministic core experiment below
also shows that a small-potential hit need not occur at time zero.

At the fold the lower angular drift bound fails. The conditional
scan therefore requires a fixed margin above the fold or a new
estimate through the degenerate section. For global arrival, the
cancellation component cannot be handled by the single positive log
chart used for matching signs. Connected-level averaging is a
candidate method. Results for randomly perturbed continuous
Hamiltonian systems give a diffusion on a graph of connected level
components with conditions at the vertices. Those hypotheses would
have to be established anew for discrete random twists, moving
parameters and the noncompact zero-circle limit.
[Freidlin and Wentzell](https://books.google.com/books?id=-iQST324FEUC) ·
[Yan](https://arxiv.org/abs/2307.14597)

## 3. Exact logistic split and clipped observations

With the same positive weight-adjusted prefactor $c$ for both
potentials, a logistic pair has signed integral
$c[\log(1+\epsilon A)-\log(1+\epsilon B)]$, where
$A,B$ are exponentials as above and $\epsilon>0$. Its target
$c\log(1+\epsilon)$ gives
$$
 \log(1+\epsilon A)-\log(1+\epsilon B)=\log(1+\epsilon)
 \quad\Longleftrightarrow\quad A-(1+\epsilon)B=1 .
$$
Exponentiating also transfers the upper-level inequality in the
same direction. Thus the full level, the guard test, the exact split,
the two ordinates and tilted support at any angle all agree with the
exponential model at $d+\log(1+\epsilon)/\beta$. Since the logarithm
is increasing, the zero curve of the actual sigmoid difference
instead comes from $A=B$ with the original $d$. With weights $p,q$,
signed angular speeds are $c\alpha/p$ and $-c\beta/q$ times their
respective logistic activations. Choosing $c$ sufficiently small
keeps both turns below a half revolution. This exact transfer uses
equal prefactors. For fixed positive $c$ and exponentially small
target, $\epsilon$ is exponentially small. Writing
$\widetilde F=A-(1+\epsilon)B$ gives
$$
 \frac{V}{c}=\log(1+\epsilon)+
 \log\!\left(1+\frac{\epsilon(\widetilde F-1)}
 {(1+\epsilon)(1+\epsilon B)}\right).
$$
In a regular collar, $\widetilde F$ stays bounded away from zero
and $A,B$ and their derivatives of each fixed order are polynomially
bounded in $R$. After division by $\log(1+\epsilon)$ the potential
and its derivatives differ from those of $\widetilde F$ by
$O(\epsilon\,\operatorname{poly}(R))$. This yields the same collar
bounds used in the post-entry estimate.

For independent prefactors, or direct Fourier approximations,
a generic bound must allow subtraction of two
large potentials. On the fold collar they are $O(R)$ after target
normalization, so relative errors $o(1/R)$ suffice for an $o(1)$
value error there. To retain the local derivative bounds one needs
corresponding differentiable control. Uniform tail equivalents
alone do not imply the split.

At finite parameters, let $[a,b]$ be the full interval of fast-to-slow
ratios attained on a connected clipped angular window of the outer
graph. The axis support is at $k=\max(a,\min(\alpha/\beta,b))$.
Indeed $x'(h)$ has the sign of $\alpha/\beta-h$ and the clamped
ratio is attained. One or both reflected points may lie in the
window. In the regular limiting regime and for a fixed scaled clip
$[l,m]$ in $z=R\phi$, the tilted support limit is the earlier
[signed-cap maximum](smoothing-signed-cap.md#tilted-support-including-a-gap-in-the-radial-graph)
restricted to $[l,m]$. Uniform local expansion on this compact
interval suffices. For the sampled walk use the full turn after
entry and filter its angular samples. For $l<m$, the mesh gives
lower samples approaching every point, including the endpoints
from the interior, and the collar bound gives the upper estimate.
A singleton angular window requires an angular tolerance.

For $w=0$ and $1<D<2-\log 2$, put
$z_*=\sqrt{(2-\log 2-D)/\gamma}$. The axis score is strictly increasing
with $|z|$ up to $z_*$ and decreasing thereafter. In the ratio
variable its angle-dependent numerator is $D+2\log c-c$ with
$c-\log c=D+\gamma z^2$ and $c>1$. The selected absolute angle is
therefore $z_*$ clamped to
$[\min_{z\in[l,m]}|z|,\max_{z\in[l,m]}|z|]$. The observer sees
both supporting ordinates only if the window contains both signs
of the selected angle. A window that misses both true peaks can
report a clipped endpoint as its maximizer. At $D>2-\log 2$ the
score decreases in $|z|$ and a window containing zero retains the
axis maximizer.

The endpoint-normalized ordinary Fourier profile can instead give
a false freeze after clipping. At the midpoint of two equal disks
of radius $1/4$ both squared gaps are $3/16$. Choose the width
$h=(3/16)/\log(\cot^2(\theta/2))$ so the sigmoid activation is
$\sin^2(\theta/2)$. For $a_j=(-1)^j/(2j+1)$ the replay evaluates
$$
 \frac{\sum_{j=0}^{80}a_j(1-\cos((2j+1)\theta))}
      {2\sum_{j=0}^{80}a_j}.
$$
At $\theta=\pi/9$ and $17\pi/162$ the values lie respectively in
$(-.000126,-.000125)$ and $(.004025,.004026)$. To check these
intervals, reduce the rational multiples of $\pi$ to $[-\pi,\pi]$,
use $3.14159265358979<\pi<3.14159265358980$ and sum the cosine
polynomial through degree 24 with error at most $3.142^{26}/26!$.
When clipped to nonnegative activation,
both letters in the first trial fix the midpoint exactly. In the
second trial one letter moves it. The positive trial verifies
one-step motion. The sampled split comparison itself is for the
balanced logistic walk.

## 4. The pulse budget on a single turning circle

Use the [sharp pulse duration](walls-pulse-duration.md#2-unrestricted-widths-lean)
$L_*$ for the binary interval observation with cutoff $K\ge6$ and
$t$ bit substitutions. For any permitted period and placement, if
the minimum hard clearance in radial distance is $m>0$ and
$(L_*-1)e^{-a/h}$ is below both $m$ and the tracking radius in the
[escape replay](smoothing-escape.md), every bit needed for recovery
is preserved. The same guarantee holds for a varying prefix whose
length satisfies that bound with constants uniform over the tested
placements. A fixed finite family with positive clearances supplies
uniform constants by taking its minima.

For one repeatedly applied letter there is an exact, less
conservative criterion. In separation-one units the moving point
stays on a circle of radius $\rho>0$ about the left center. With
right radius $q$ and a nonconstant flag the closed observed arc is
$\{|\phi|\le\theta_0\}$, where
$\cos\theta_0=(\rho^2+1-q^2)/(2\rho)$. The two endpoints are distinct
and $0<\theta_0<\pi$. Assume the $n$ hard sites avoid those
endpoints. The smooth turn differs by a fixed angle of magnitude
$\varepsilon_n=(2\pi/n)\lambda_n$, where
$\lambda_n=1/(1+e^{(\rho_{\rm disk}^2-\rho^2)/h})$ for an interior
logistic turn about a disk of radius $\rho_{\rm disk}$. Measure
the directed angle in the direction of this turn error. For hard
site $j\in\{0,\ldots,n-1\}$ let $d_j>0$ be the distance to the
first arc boundary in that direction. At tick $i=j+kn$ the
smooth site is displaced from that hard site by
$\varepsilon_n(j+kn)$ in the chosen direction.

Suppose $n\varepsilon_n<\min(2\theta_0,2\pi-2\theta_0)$. Then the
first discrepancy in that residue occurs at the first $k\ge0$
with $\varepsilon_n(j+kn)\ge d_j$ if the hard bit is outside,
or with $\varepsilon_n(j+kn)>d_j$ if the hard bit is inside.
The strict comparison is forced by the closed flag at the boundary.
The first crossing can overshoot by at most $n\varepsilon_n$, so
it cannot skip the entire opposite arc. In the outside case take
$k=\max(0,\lceil(d_j/\varepsilon_n-j)/n\rceil)$, and in the
inside case take $k=\max(0,\lfloor(d_j/\varepsilon_n-j)/n\rfloor+1)$.
The earliest discrepancy $J$ is the smallest resulting $j+kn$.
Consequently the sharp pulse duration fits in the identical prefix
exactly when $L_*\le J$. In particular
$(L_*-1)\varepsilon_n<\min_j d_j$ suffices without the no-skip
hypothesis. An earlier mismatch can still be tolerated by an error
budget, so this tests exact prefix agreement rather than necessity
for recovery after smoothing.

A growing-order witness is available with positive turn margin.
For common disk radius $q$ with $1/2<q<1$, set
$\rho=\cos(\pi/n)-\sqrt{q^2-\sin^2(\pi/n)}$ at sufficiently large $n$,
and put a hard site on the center of the flagged arc. The arc
half-angle is $\pi/n$, exactly one site is flagged, and
$\min_j d_j=\pi/n$. For $q>1$ use instead the complementary
singleton with $\theta_0=\pi-\pi/n$ and
$\rho=\cos\theta_0+\sqrt{q^2-\sin^2\theta_0}$. Place a hard site
at angle $\pi$, the centre of the complementary arc. In either case the
interior squared gap is $2q-1+O(n^{-2})$ and
$$
 \frac{1}{2\lambda_n}\le J\le \frac{1}{2\lambda_n}+n
 \qquad (n\lambda_n<1).
$$
The lower estimate follows before any boundary, and a residue at
minimum clearance gives the upper estimate. In particular testing
$(L_*-1)\lambda_n<1/2$ guarantees exact agreement for that
placement. Arbitrary off-rim placements do not have a uniform
positive angular margin, even at fixed $n$. Varying the seed phase
can put the first tick just before a boundary in the drift direction
at any fixed small nonzero error, producing a mismatch at tick one.
Thus a global growth comparison needs clearance or a bound on the
number of angularly sensitive ticks.

## 5. Reproduction and next tests

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing.OuterEntryCheck
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/OuterEntry.lean
~~~

The script uses $R=6$, $\alpha=2/3$, $\beta=1$, $\epsilon=.004$,
equal independent letter probabilities generated by a fixed
pseudorandom sequence, and weight-adjusted speed prefactor $.004$.
It retunes $d$ by $-\log(1+\epsilon)$ before evaluating the logistic
potentials. Two nearby core starts trigger the small signed test
at tick zero, and a start at the slow center triggers it at tick
1479. All three core outer-entry observations are censored at 120000
ticks. For the two near-entry starts in each row the first outer
entries occur at ticks 1 and 3.

| $D_R$ | Exact maximizing scaled angles | Observed effect after entry |
|---|---|---|
| .74 | $\pm .51980$ | Both flank maxima exceed the axial strip. The clip $[.25,.75]$ keeps only the positive peak, and $[-.20,.20]$ reports a point near an endpoint. |
| 1.16 | $0$ | The axial strip exceeds both flanks. The clip $[.25,.75]$ puts the observed maximum near its lower endpoint. |

Across the four completed scans the maximum deviation of the
normalized signed level from one lies between $.0199$ and $.0278$.
The finite grid-free walk samples need not give identical heights
on two flanks. The finite Fourier control reports activation
$-.000126$ and $.004026$ before clipping. An independent Cartesian
exponential calculation gives the same finite supporting abscissas
$5.839084$ and $5.884431$. Direct iteration of hard and smooth disk
flags agrees with the first-discrepancy formula at orders $7,19,9,31$.
For radii $.75,.75,1.25,1.25$, widths $.1,.09,.28,.23$ and phases
$0,.027,\pi,\pi+.013$, the first discrepancies are $63,114,108,310$.

Next, estimate the arrival probability from a fixed compact law, and
test it separately for the positive and negative sides of the
cancellation circle. A useful intermediate calculation is the
transition probability across a collar of that circle for a bounded
density, on horizons where the simple area bound stops giving
decay. The pulse criterion passes a physical duration budget back to
the [disk observer](walls-pulse-duration.md). For growing collections
of placements, count susceptible ticks and compare the resulting
error budget with the positive-clearance bound.
