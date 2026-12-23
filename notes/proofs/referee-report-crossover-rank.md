# Independent review of moving twist rates and planar return rank

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [twist crossover](smoothing-twist-crossover.md) uses centers
$0,1$ and angular speeds in radians per letter. The
[rank and tube tests](critical-planar-rank.md) use centers $-1,1$
and clockwise hard turns. In the former the flux identity and kernel
bounds have Lean proofs from explicit hypotheses. The passage and
sampling arguments are written. In the latter Lean proves the rank
implications from return data, the varying-projection criterion and
the thirteen-site obstruction. The seven mixed gaps use additional
written arguments. They admit a common margin of $0.001$ on each
side of the listed radii. The exact first radius at seven and its
algebraicity remain open.

## From two radii to one integral

Put $P=p\int_t^\infty\omega_0$, $Q=q\int_s^\infty\omega_1$,
$V=P+Q=e^{-\alpha u}$, $h=Q/V$, $A=p\omega_0/V$ and $B=q\omega_1/V$.
The determinant of $(u,h)$ in squared distances $(t,s)$ is
$-AB/\alpha$. Its sign agrees with decreasing $h$ on the upper
semicircle. On that half write $y=\sqrt t\sin\theta$ and
$k=1-\cos\theta/\sqrt t$. At fixed level,
$h'=At'=-B(kt'+2y)$, whence $h'=-2yAB/(A+kB)$.
At high levels $k>0$. The positive tails give strictly decreasing
potential in $t$ at fixed angle and hence one exterior solution
per angle. Each realizable inverse pair is on this graph because
both inverse squared radii tend uniformly to infinity.

The second vector field changes level at rate $-2yABV/(\alpha q)$.
Using $t_u=\alpha/(A+kB)$ and the two reflected halves gives
$$
 D=\frac{2V^2}{\alpha pq}\int_{h(\pi)}^{h(0)} A B y\,dh .
$$
The positive-part ordinate is zero outside that interval.
Integration by parts of twice the upper angular integral of $t$
gives the area formula, with boundary term $2\pi t(h(\pi))$.
This checks both factors of two against the doubled area convention.
[The Lean substitution](../../TDCSG/Smoothing/TwistCrossover.lean)
requires both fraction derivatives. Strict decrease and integral
positivity use a separate theorem with continuity and nonnegativity
of the weight on the realized interval. A concrete test with
$h=4-\theta$, $A=B=k=y=1$ and $t'=-1$ satisfies the abstract
derivative and positivity hypotheses. The physical inverses above
give the required fractions in $(0,1)$.

In the [uniform estimates](smoothing-twist-crossover.md#control-near-both-moving-endpoints),
the signed gap $d$ uses the near tangency in squared distances.
The positive terms in the factorization $4y^2=z_+g_+$ have
$z=s-(\sqrt t-1)^2$ and $g=(\sqrt t+1)^2-s$.
Linearizing the exponential radius changes each factor by the
same nonnegative amount, at most $X^2/(4R^3)$ for
$X=-\log(1-h)/\alpha$. In $\xi=\log((1-h)/h)/\beta$,
the derivatives of the exact exponential factors are
$1-h+(\beta/\alpha)h(1-1/\sqrt t)$ and
$-(1-h)-(\beta/\alpha)h(1+1/\sqrt t)$. Their absolute values
are at least $1/2$ at high levels. This controls integration of
the inverse square root at each simple zero, so the relative
error from the linearization has order $R^{-3}$.

For negative $d$ tending to minus infinity, the relevant union of
supports lies in $h\le C e^{\beta d}$. Shifting $\xi$ by $d$ then
leaves an exponentially decaying majorant times $e^{2\beta d}$.
Keeping that factor in every integrated error justifies relative
estimates even for a very small flux. Integrating the primitive
$h^2/2-h^3/3$ at odds $e^{\beta(d-r^2)}$ yields the
[Lean kernel](../../TDCSG/Smoothing/TwistCrossoverKernel.lean).
Its leading Gaussian integral is
$e^{2\beta d}\sqrt{\pi/(2\beta)}/4$. In the curvature correction,
the density proportional to $\sqrt w\,e^{-2\beta w}$ has mean
$3/(4\beta)$, giving the term $-3/(32\beta R)$. For large positive
$d$ the even weight in $\xi$ cancels the odd term and has mass
$1/6$. These estimates also give the intermediate and finite-gap
limits in the article. The uniform tail error $\eta$ remains in
the relative bound for nonexponential profiles.

## Passage, the cloud and the cap

I checked the [corrected drift](smoothing-random-twist.md#the-corrected-drift)
with a common truncation order $K$ satisfying
$K\inf\alpha\ge\sup\beta$. Use matching signs after reflection,
weights bounded away from zero, uniform positive exponential
equivalents and derivative bounds, and the uniform logarithmic
derivative limits. Minimality and joint continuity on the compact
family enter the steering arguments. For rate gaps at most
$t^{-1/4}$ the weighted error $(\beta-\alpha)Q/V$ is small directly.
For larger gaps the bound $Q/P\le C e^{-t^{3/4}+C\sqrt t}$ applies.
This yields $u_t\to1$ and $u_{tt}\to0$ uniformly. Factoring out
$\sin\theta$ in the second radial velocity permits differentiation
even near its zeros. With $B_*=1/D$ the result is
$(\log B_*)'=2\beta+o(1)$. Hence the integral clock
$C(b)=\int_{U_0}^b S_{\rm area} B_*$ is asymptotic to
$\pi b B_*(b)/\beta$. The quantitative errors use $C$ itself.

For the stopped argument the area input gives drift one up to an
exponentially small exterior error since $S_{\rm area}'=\int t_u$.
Clipping below a common collar preserves nonnegative drift.
Compactness gives a finite word menu to a region of uniformly
positive drift and positive probability for each chosen word.
Stopping in blocks and using the small radial overshoot bounds the
mean from every sublevel start by $O(C(b))$. Restarting supplies
a uniform exponential tail. In the occupation estimate write
$B=B_*(b)$. The first cutoff test costs $O(C(b)/b)=O(B)$ and
its supremum is $o(B)$. Steering from a fixed compact to the
controlled annulus has bounded multiplicity before the first hit,
since every intermediate image stays below $b$ for large $b$.
The decreasing input then controls the expected sum of the exterior
errors by $O(B)$. A translated bump bounds expected visits to any
unit band by the same order, uniformly in the band. Its corrected
test is bounded below uniformly because the positive integral just
below the transition dominates the correction, which vanishes
above the support of the input.

Geometric growth now gives $O(B C(b))$ for the expected sum of
the clipped area test before hitting. In the discounted identity
the multiplier $1-e^{-s/C(b)}$ reduces this term to $O_s(B)$.
Dividing by $C(b)$ gives the stated $O_s(1/b)$ absolute error
in the Laplace transform. The ordinary telescoping argument gives
$O(1/b)$ relative error for the mean. The exponential tail allows
all positive moments. These arguments concern independent letters,
with one fixed system during each run.

The near ray minimizes the level on a circle of prescribed large
radius. Hitting its level is necessary. Hitting a fixed positive
level excess and completing one turn suffices with probability
tending to one. The stopped drift and squared jumps over
$O(e^{\alpha m})$ letters on a unit collar at level $m$ give a
summable failure bound at tolerance $1/m$. Filling integer levels
and then the compact core is therefore valid in probability.
For the latter step the event of visiting every ball of a finite
open net by a fixed horizon has lower semicontinuous probability.
Compactness upgrades the individual recurrence bounds to a common
horizon.

Writing $C(b_n)=n$, the two-disk sandwich has squared radii
$R^2=b_n+a$ and $S=\alpha b_n/\beta+\log(qc_1/\beta)/\beta$
up to bounded errors. The Gaussian factor when $d<0$ contributes
$-\min(d,0)$ to $\log n/(2\beta)$ beyond $\alpha b_n/\beta$,
up to $O(\log b_n)$. Thus the extra radius at the slow center
is $\min(1,(1-\alpha/\beta)\sqrt{b_n}/2)+o(1)$. This is an
additive statement at separation one.

At finite limiting $d$, the maxima through $n$ and through
$n-\lfloor n^{3/4}\rfloor$ are ordered and have the same centered
Gumbel limit. A finite grid in a tight window makes their difference
$o_{\mathbb P}(1)$. Applying completed turns to the first hits of
these fixed grid levels avoids conditioning on the time of the
maximum. The spare horizon suffices since a turn uses
$n^{\alpha/(2\beta)+o(1)}$ steps. The sampled support differs from
the maximum contour by $o_{\mathbb P}(1/R)$. Its radial deviation
is $O(1/R)$, so any supporting ray lies within $O(1/R)$ of the
test direction. The profile on the angular scale $R^{-1/2}$ thus
survives maximization, giving equation (8) of the
[cap proof](smoothing-twist-crossover.md#the-forward-cap-at-tangency).
Recovering the fast direction this way presumes a known slow origin.

For opposite signs the near and far absolute tail ratios on the
slow reference circle for pure exponentials are $e^{\beta d}$ and
$e^{\beta d-4\beta R}$. They straddle one at equal rates for large
$R$ and also for strictly unequal moving rates with $d$ bounded
away from zero on the positive side. For fixed distinct rates,
slow dominance instead holds eventually. These checks delimit
the positive chart. They leave other passage coordinates open.

## Return rank at the maximum

At the overlap threshold $U$ the assumption $U^2\notin P$, for
$P$ the real rotation field, gives a smaller fixed lens and
infinite strict orbits in the open overlap. Each switch changes
center in that open overlap. The finite path argument preserves
the terminal sheet as well as the site. Consecutive powers of one
turn combine without changing the slope. On a limiting alternating
path lying entirely on the two rims, each noncorner internal site
and its neighbor about the closer center have both distances equal.
They coincide or are conjugates. The first case fixes a center,
and the second puts the site on a line for each fixed turn.
This gives finitely many rim candidates. A repeated limiting
site and slope gives identical prefix affine maps and a repeated
lifted vertex already on the approximating paths. Thus the visits
to the smaller core have uniformly bounded gaps even for shortest
finite paths.

The minimal compact set is obtained inside the maximizing set
by invariance under returns to the open core. Openness of strict
replay makes the orbit closure invariant. After division by the
sheet slope and subtraction of a tree offset, the bounded arrows
give finitely many additive steps. Closing each with tree paths
gives an abstract cycle sum. It imposes no common domain on the
entire cycle. These steps give the two hypotheses of
[Returns](../../TDCSG/CriticalRadius/PlanarRank.lean).
An infinite ray gives infinitely many normalized points because
each sheet chart is injective. Paths to the dense returns start
at a common base. The latter condition is essential when a nondense
group confines all reachable points in the bounded set to finitely
many parallel lines.

For a dense group of rational rank at most three, the integer height
bounds the possible overshoot at the first upward crossing. The set
of corrections with bounded height and bounded norm is finite.
Avoiding their translates of the compact set with empty interior
is an open condition, so finitely many positive heights suffice
for all starting sites. Applying this also to the opposite height
bounds both sides of the walk. In the
[coset argument](../../TDCSG/CriticalRadius/PlanarRankCosets.lean)
one realization of each finite table of labeled steps suffices.
Centering every walk with that table by these representatives
keeps its steps in the chosen group. Padding by zero gives the
same bound for finite paths after adjoining zero to the step set.

A patch in one section fills its open core by recurrence,
reverse replay and connectedness. This suffices for $F=U$
since that section includes the fixed lens. Thus
[empty_of_gap](../../TDCSG/CriticalRadius/PlanarRankSheets.lean)
and the nonlinear rank bound at a strict gap need no access
hypothesis from the outer collar. Without a gap, the second
argument uses access, connectivity and the rotation of cycle
sums under simultaneous relabelling. To check connectivity,
alternation supplies a nonidentity power on each side with
both endpoints in the open overlap. Perturb off the center
and take two consecutive orbit sites in the connected overlap
arc of that circle. This supplies each generating slope.
After filling all sheets, the cycle span is preserved by a
primitive root and contains a nonzero vector. The powers of
the root give at least the cyclotomic dimension. For totient
four the rank bound and containment imply equality of rational
spans. These geometric links from actual motion to the Lean
hypotheses are written arguments.

## The mixed intervals have a common margin

I enumerated divisor pairs and checked all seven mixed rows of the
[integer replay](../../scripts/critical-radius/PlanarRank.lean). In the chart
$p=c(1-z/v)$, switching to digit $j$ multiplies the displacement
about $c$ by $v/e_j$. The divisibility test is for the current
order, starting on the right. The last orientation permits every
subsequent word. The initial rational coordinate lies in the
covered square. Even length cancels its contribution to the
increment, and the positive conjugate gain prevents repetitions
at word ends. Since the chart has only finitely many possible
orientations and center signs this gives infinitely many sites.

I separately propagated all four corners of each flagged cell,
adding $2t$ to the component errors at prefix length $t$ after
scaling by $10^6$. The radical bounds in the article give component
errors below one for the tabulated roots. The twelvefold and
eightfold tables use $\sqrt3/2$ and $\sqrt2/2$, and the tenfold
sine entries follow by squaring $\sqrt{10\pm2\sqrt5}/4$.
All 1,748 cell-prefix checks and the three minima in each row
agree. The smallest disk, return and conjugate slacks across
the rows are respectively $13,887,776,184$, $2,818$ and
$1,732,002$ in their scaled tests.

In fact each listed $r$ satisfies
$$
 F<r-0.001<r+0.001<U.
$$
For the first inequality leave the entire square and its return
maps unchanged. Lowering $R=10^6r$ by $1000$ costs at most
$8,559,000,000$ in squared disk slack since $R\le4,280,000$.
The initial square also fits strictly since its largest squared
norm is at most $(0.72^2+0.30^2)R^2$. The finite set of strict
inequalities allows a further decrease.

For $(3,12),(4,6),(4,8),(4,12),(5,10)$ the right center and its
left polygon remain a finite orbit at the increased radius.
The least positive distances from the polygon to the right center
are $2\sqrt3$, $2\sqrt2$ and $\sqrt{10-2\sqrt5}$ according to
left order, all strictly large enough. In the tightest comparison
$\sqrt5<2.236068$ gives $10-2\sqrt5>2.351^2$.
For $(6,12)$ use
[the minimum-order theorem](../../TDCSG/Supercritical/OverlapMono.lean)
to get $U\ge2$.

For $(3,4)$ I independently generated the orbit of $1-2\sqrt3$
with exact pairs of rational coefficients in $\mathbb Q(\sqrt3)$,
using multipliers $(-1-i\sqrt3)/2$ and $-i$. The thirteen sites
give squared active distances
$16-8\sqrt3,24-12\sqrt3,12,16,40-16\sqrt3$ and excluded distances
$36,16+8\sqrt3,48-12\sqrt3,60-24\sqrt3$. The smallest exclusion
is $60-24\sqrt3>4.281^2$. The seed is in both disks, so the
same trap works at $4.281$. Attainment of universal infinitude
on the closed overlap gives strictness of each upper comparison.
The [Lean trap](../../TDCSG/CriticalRadius/PlanarRankTrap.lean)
proves the bound at $4.28$. The enlarged margin here is written.

## Tubes at the first minimum

The [finite paths](../../TDCSG/CriticalRadius/PlanarRankTubes.lean)
test injectivity of the pair of pulled-back center and disk label.
The allowed excess $1/(m+1)$ decreases with length $m$. A longer
witness at a smaller radius can therefore be restricted to a
window of the required length. A missing color in that window
would contradict minimality of the number of colors once the
shorter length with no such witness has been chosen. Zero colors
fail even on the first vertex. As a positive control I checked a
one-step path at seven with the two centers, seed zero, radius one,
two colors and projected diameter zero.

The binary flags retain bounded gaps at the limiting radius.
The sets of parameters fitting successive finite collections of
flagged differences are closed, nested and nonempty. Compactness
gives a single projection and the finite displacement list up to
the gap bound gives finitely many offsets. Joint properness with
an integer height is needed for that projection. At seven the
[coordinate map](../../TDCSG/CriticalRadius/PlanarRankSeven.lean)
is injective by independence of the first six doubled powers.
The seventh is minus their sum. For a largest direction coordinate
$j$ normalize $u_j=1$, $\|u\|_\infty=1$. The residual of an error
$e$ is $e-e_j u$, of norm at most $2\|e\|_\infty$. Two points
within $C$ of one affine line thus have residual difference at
most $4C$. Bounding that residual and the integer coordinate $j$
bounds all coordinates. The charts allow new lines at each length.

The conclusion includes algebraicity in addition to the degree
bound twelve. Existence of the full sequence of witnesses is an
open hypothesis. If the conclusion fails, sufficiently small total
velocity variation on a long segment would put it within one unit
of a line by summation. For unit directions omit zero steps and
multiply total turning by the segment length and the speed bound
$1+2C$. Disjoint fixed-length blocks then force linear growth in
either variation. This last implication is a written consequence.

## Reproduction and limits

Both scripts passed with the public modules built.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG TDCSG.Smoothing.TwistCrossoverCheck \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean scripts/critical-radius/PlanarRank.lean
caffeinate -i lake env lean --run scripts/smoothing/TwistCrossover.lean
~~~

The build included all 23 example modules. Existing unused-tactic
warnings came from the order-eight and order-twelve modules.
All 4,654 self-tests and 16 animation checks passed, with no label
spacing failures. The [native plate replay](../figures/physics/README.md)
with separate sine and cosine calls matched plate 16 exactly.
The [crossover script](../../scripts/smoothing/TwistCrossover.lean) reproduced
the six integral clocks, both sign tests and the deterministic caps.
Independently solving the angular level equation and using 2,048
midpoint samples on the upper semicircle reproduced all 17 ratios
to the uniform approximation to six decimals. Direct angular
maximization agreed with the nine displayed cap readings within
$0.000005$. These checks are numerical. They do not simulate the
moving-family limit or certify floating-point errors.

Fresh clients using the three planar imports of the script with
[TDCSG.Smoothing](../../TDCSG/Smoothing.lean), and separately
[TDCSG](../../TDCSG.lean), checked the types and axioms of all
76 public roots. There are 59 planar and 17 twist declarations,
comprising 49 theorems, 21 definitions, two inductive types,
two constructors and two recursors. Use the
[empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and the following selector.

~~~lean
  let selected (m : Name) :=
    m.toString.startsWith "TDCSG.CriticalRadius.PlanarRank" ||
    m.toString.startsWith "TDCSG.Smoothing.TwistCrossover"
~~~

The default Lean kernel accepted the 393,003,978-byte export in
format 3.1.0 from an empty environment. I matched each root by name
and kind against the export. It contains 43,569 theorem names,
11,016 definitions, 1,014 inductive types, 1,120 constructors and
1,016 recursors. The only axioms in the export and the public
checks are `propext`, `Classical.choice` and `Quot.sound`.
