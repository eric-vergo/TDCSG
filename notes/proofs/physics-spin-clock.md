# A signed disk orbit and its smallest odd clock

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A clockwise step on a disk moves a point one site. Its continuous
half-angle lift also moves a chosen real line in the spin fiber. At odd
order the line can be oriented to give one minus sign per step.
This fixes a discrete transport. A frequency bound selects an interpolation,
and a separate measurement prepares the resulting probabilities.

**Theorem.** Let $N=2M+1$, $M\ge1$, and $0<2M|\epsilon|\le1$. A fixed
Hamiltonian, unit input and fixed positive operator-valued measurement
can realize the law below for every real time within dimension $d$
exactly when $4M\le d^2$. Requiring cyclic covariance with a commuting
unitary gives the same answer. Even a mixed state needs that dimension.
For the lower bound a single outcome at $N+d^2$ successive integer times
suffices. With all outcomes, $d^2+1$ times suffice.

[SpinClock.sharp](../../TDCSG/Physics/SpinClock.lean) formalizes the two
pure-state equivalences in an energy basis. The mixed-state test
`mixed` uses the trace in a tick eigenbasis. The upper bound constructs
actual positive complex matrices. The finite tests concern exact data.
The noisy estimate and the dimension test for the suspension below
are written arguments.

## The sign and the band

Write $\zeta=e^{2\pi i/N}$, and index a noncentral seed $z$ about $c$
by $z_j=c+\zeta^j(z-c)$. Assume $0<|z-c|\le r$. The strict action uses
$|z-c|<r$. All points have the same distance and the labels are distinct.
The first column of the moving frame is $(1,0)^T$. An active clockwise
gate multiplies this column by $s=e^{-\pi i/N}$ and rotates the point by
$s^2$. This follows directly from the upper triangular gate
$F(c)\operatorname{diag}(s,\bar s)F(-c)$ with shear $F(c)$.
The choice of $s$ follows by continuous lifting from the identity.
An inactive gate is the identity.

A pinned branch $g_j^2=\zeta^j$, $g_0=1$, must satisfy
$g_{j-1}=-s g_j$ for the edge to carry a minus sign. Iteration requires
$(-s)^N=1$, equivalent to odd $N$ since $s^N=-1$. Then the unique
solution is $g_j=(-s)^{(-j\bmod N)}$. Thus in the real line generated
by $(g_j,0)^T$, or its complexification, the actual bundle permutation
takes
$$
 (z_j,(g_j a,0)^T)\longmapsto
 (z_{j-n},(g_{j-n}(-1)^n a,0)^T)
$$
after any integer $n$ clockwise steps. Negative powers are inverse
steps. A full circuit negates the fiber even on the closed rim.
At the center the labeled points coincide. Outside the disk the
actual gate stays inactive. The line orientation and which lift was
chosen matter. A scalar sign alone disappears on a ray.
[Transport proofs](../../TDCSG/Physics/SpinClockTransport.lean)

Let $S e_j=e_{j-1}$. Remove the constant line of $-S$. On the
remaining Fourier coordinates with analysis sign positive, the tick
is $-\zeta^{-k}$, $1\le k<N$. Its unique shortest real angular
frequency is $\omega_k=\pi(1-2k/N)$. Indeed $|\omega_k|<\pi$ and
any other representative differs by a nonzero multiple of $2\pi$.
Lean proves this scalar minimization in `least_frequency`.
For the matrix statement, any skew logarithm commutes with its
exponential, hence acts separately on its simple complex eigenspaces.
The squared Frobenius norm is the sum of the frequency squares in
this orthonormal basis. The minimizing choices are conjugate-paired,
so give a real skew generator. A real skew map cannot exponentiate to
$-1$ on the one-dimensional real constant line. These matrix deductions
are written.

Restore a uniform background after evolving the centered point mass.
With gain $\epsilon$ the site law is
$$
 p_j(t)=\frac{1+\epsilon\sum_{k=1}^{N-1}
     \zeta^{-jk}e^{i\omega_k t}}{N}.
$$
Conjugate pairing gives reality. The triangle inequality bounds the
deviation from $1/N$ by $2M|\epsilon|/N$. Times zero and one attain
the two extremes at sites $0,-1$, so the stated interval is sharp
for nonnegativity. At zero gain one dimension suffices.
For every complex starting time,
$p_{j-n}(t+n)-1/N=(-1)^n(p_j(t)-1/N)$.
This is `site_shift`, and `integer_sample` realizes it on the bundle.
For $t=0$ the answer is
$1/N+\epsilon(-1)^n(\mathbf1_{j=-n}-1/N)$ at output label $j$.
Intermediate times refer to the chosen clock. A fractional hard word
has not been assumed.

## A finite dimension witness

In an eigenbasis of a fixed unitary tick let its phases be $\mu_v$.
For any input matrix $\rho$ and detector $E$,
$$
 \operatorname{tr}(E U^n\rho U^{-n})=
 \sum_{v,w} E_{vw}\rho_{wv}(\mu_w/\mu_v)^n .
$$
The [finite test](../../TDCSG/Physics/SpinClockBound.lean) allows even
arbitrary complex coefficients and nonzero multipliers.
The target at one label has $N$ distinct bases $1$ and
$\lambda_k=-\zeta^{-k}$ for $1\le k<N$, each with nonzero coefficient.
The latter satisfy $\lambda_k^N=-1$.

If one target base is missing, apply the product of $T-b$ over all
other target bases and all candidate bases, where $T$ advances the
sample index. At most $N-1+d^2$ factors are needed. Evaluation at zero
uses only the stated samples and leaves exactly one nonzero term.
This contradiction forces all ratios. With all labels, take one
Fourier coefficient across outcomes first. A single target exponential
remains, so $d^2$ factors suffice. Any fixed starting tick just changes
nonzero coefficients by phases.

Color $v$ by the open upper half-plane together with the positive real
axis versus its negative, applied to $\mu_v^N$. Each required ratio
connects opposite colors. For class sizes $x,y$ there are at most $2xy$
ordered pairs. Therefore $N-1\le2xy\le d^2/2$. This count is immune
to aliasing of energies at integer times. The same continuous-time
bound applies on any real interval of positive length by the identity
theorem for the finite exponential sums, a written deduction.

### An explicit tolerance for one label (written)

For $d\ge1$ put $\delta=1/(Nd)$. Suppose all $N+d^2$ readings of a
unitary clock differ from the target by at most $\eta$, where
$$
 \eta < \frac{|\epsilon|\,\delta^{d^2}}{N\,2^{N-1+d^2}}.
$$
Every nonconstant target base has some ratio at distance less than
$\delta$. Otherwise the same product, now retaining repeated factors,
has output modulus at least $|\epsilon|\delta^{d^2}/N$ on the target.
Indeed the target polynomial is $(X-1)(X^N+1)/(X+1)$. At such a root
the modulus of its derivative is
$N|\lambda_k-1|/|\lambda_k+1|\ge N\sin(\pi/(2N))\ge1$.
Each unit-modulus factor at most doubles the sample error.

Distinct targets are separated by at least $2\sin(\pi/N)>2\delta$,
so they still require distinct ordered edges. Along any selected edge
$|\mu_w^N+\mu_v^N|<N\delta=1/d$ by telescoping powers.
An odd simple cycle of length at most $d$ would put a unit complex
number within distance one of its negative by summing the alternating
errors. This also rules out loops. The graph is bipartite, since
shortest-path parity colors each component in the absence of odd
cycles. The same dimension bound follows. The tolerance is conservative
and concerns absolute probability error, without a statistical
assumption on observed counts.

## Matching positive operators

At the least allowed $d$, set $x=\lfloor d/2\rfloor$, $y=d-x$.
Then $xy\ge M$ and $x(y-1)<M$ by minimality.
Also $x\le M$, since $x=1$ or $x\le x(y-1)<M$.
For $i=0,\ldots,M-1$, use row $r=i\bmod x$ and column
$l=\lfloor i/x\rfloor$. The row frequency is $2(x-1-r)$ and the
column frequency $2x(l+1)-1$. Their difference is $h_i=2i+1$.
Every vertex is incident. Write $D_v$ for degrees and give each
vertex the amplitude
$$
 a_v(t)=\sqrt{D_v/(2M)}\,e^{i\pi f_v t/N}.
$$
The degrees sum to $2M$. The Hamiltonian under the convention
$e^{-itH}$ has diagonal $-\pi f_v/N$.
[Rectangle and synthesis](../../TDCSG/Physics/SpinClockDesign.lean)

On edge $i$ let $u,v$ be its two coordinate vectors divided by the
square roots of the respective degrees. Put $b=2M\epsilon$ and
$z=\zeta^{-j(M-i)}$. Sum the following matrices over edges and
divide by $N$ to obtain $E_j$.
$$
 uu^*+vv^*+b(zuv^*+\bar z vu^*)=
 \sum_{\sigma=\pm1}\frac{1+\sigma b}{2}
 (u+\sigma\bar z v)(u+\sigma\bar z v)^*.
$$
Both weights are nonnegative including the endpoints. The outcome
sum kills the cross terms by a geometric sum. The degree factors make
the diagonal sum the identity. Each edge contributes
$1/M+2\epsilon\Re(z e^{i\pi h_i t/N})$ before division by $N$.
Pairing $k=M-i$ with $N-k$ proves the Born law. For covariance take
$g_v=-(M+1)f_v\bmod N$. On each edge the row color minus the column
color is $(M+1)h_i\equiv-(M-i)$. Conjugation by the diagonal
$\zeta^{g_v}$ advances the outcome by one and commutes with the
Hamiltonian. [Matrix proofs](../../TDCSG/Physics/SpinClockEffect.lean)

At five the frequencies are $0$ against $1,3$. At seven they are
$2,0$ against $3,7$, retaining the gaps $1,3,5$ and omitting $7$.
The dimensions are three and four. The clock prepares a labeled law.
Using a detector outcome to select a disk site requires routing and a
phase reference in the preparation. The disk action supplies neither
apparatus automatically.

## Literal fivefold return

Let $\alpha=1/\varphi$ and $x\in[0,1)$. The prescribed $n$-return
word has first matrix entry $(-1)^{n-m}$ with $m=\lfloor x+n\alpha\rfloor$.
Indeed the three branch phases are $-1,-1,+1$ and the long branch occurs
$m$ times. The full matrix is this sign times an affine shear.
[Word derivation](physics-spin.md)
Set $q_j(x)=p_j(Nx)-1/N$ for **any** odd profile order $N$. The
frequencies show $q_j(x+m)=(-1)^m q_j(x)$. Consequently
$$
 (M_{\rm word})_{00}\,q_j(\{x+n\alpha\})=q_j(x+n(\alpha-1)).
$$
Lean proves this as `return_profile`. It concerns a weighted pullback of
an explicitly supplied profile. An open-path sign depends on endpoint
frames. The corresponding lattice character is negative on $(0,1)$
and positive on $(1,1)$, while the tenfold character is trivial.

**Next Lean target, written proof.** Restore $1/N$ after the return.
The same minimum clock dimension holds for this sequence at each fixed
$x$. The upper bound starts the clock at $Nx$ and advances time by
$N(\alpha-1)$ per return. For the lower bound replace the target bases
by $1$ and $u^{N-2k}$ where $u=e^{i\pi(\alpha-1)}$ has infinite order.
These remain distinct. The same finite difference test applies. In each
orbit of multiplication by $u$, choose an origin. The unique integer
exponent of each eigenphase relative to its origin has opposite parity
at the ends of every required edge. Apply `cross_bound`.
The next discriminating test is a finite tolerance uniform in the
launch coordinate using the continued fractions of $\alpha$. A separate
question is the shortest sufficient exact sampling window.

## Comparison and replay

The energy differences are the Fourier mechanism of
[Schuld, Sweke and Meyer](https://arxiv.org/abs/2008.08605).
Products of shift differences are classical annihilating filters, as
in [Vetterli, Marziliano and Blu](https://www.ee.cuhk.edu.hk/~tblu/monsite/pdfs/vetterli0201.pdf).
The full rectangular ruler is an odd graceful labeling of a complete
bipartite graph, a known class discussed by
[Bonney, Fox and Patten](https://openjournals.bsu.edu/mathexchange/article/download/6083/3320/14383).
Here the selected odd spin harmonics require only a prefix, and the
degree factors give a positive measurement on that truncation. The
proof uses none of these external statements as premises.

Run from the project root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.SpinClock
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/SpinClock.lean
```

The [downstream script](../../scripts/physics/SpinClock.lean) checks the signed
rim, inverse step, inactive input, even obstruction, return sign, a dark
label at maximum gain, and small clock dimensions. Its integer sweep
checked all 131,328 retained edges for 512 odd orders from 3 through
1025. The printed dependencies use only propositional extensionality,
classical choice and quotient soundness. The sweep is an exact finite
check separate from the proofs. Even-order clock minima, a direct
formal diagonalization of arbitrary Hamiltonians and a physical
implementation of the detectors lie outside these results.
