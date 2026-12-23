# Vanishing caps and the signed support transition

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For matching signs, the cloud retains a Gaussian peak in support even after it looks circular at the ordinary length scale. Removing the first harmonic recovers an unknown origin in one pass. For opposite signs, the same local sampling argument gives a trough if the physical maximum is localized. The positive passage theorem supplies localization for matching signs. A counterexample below rules out simply reusing its logarithmic coordinate for opposite signs.

For a difference of exponentials near cancellation, two support points can coexist with a level meeting every ray. The radial fold and the split of the forward support have different thresholds. Their scaled limits are $1$ and $2-\log 2$. At the exact finite support transition the contour has fourth-order contact and the support has a $4/3$ power law.

**Proof status.** Lean proves [exact inversion and strict support certificates](../../TDCSG/Smoothing/SignedCap.lean), the [sharp finite dichotomy and gap derivative](../../TDCSG/Smoothing/SignedCapThreshold.lean), [localization and extremum inequalities](../../TDCSG/Smoothing/SignedCapBounds.lean) and [finite support readout](../../TDCSG/Smoothing/SignedCapReadout.lean). The limiting geometry, probability and sampling proofs are written. The [downstream tests](../../TDCSG/Smoothing/SignedCapCheck.lean) include an actual two-point example at $R=4$, $d=0$, $\alpha=1$, $\beta=2$.

## The vanishing cap

Use the [moving-rate conventions](smoothing-twist-crossover.md#exact-flux) with centers at distance one. Take the slow center as coordinate origin and the fast direction as angle zero. In these coordinates $t=|z|^2$, $s=|z-1|^2$. Orient so the slow exterior velocity is positive. Let $P(t),Q(s)$ be the **positive** letter-weighted integrals of the magnitudes of the two exterior angular velocities in radians. Write
$$
 V=P+\sigma Q,\qquad \sigma\in\{1,-1\},\qquad u=-\log V/\alpha
$$
where $V>0$. Use the same uniform exponential equivalents, smooth exterior derivative bounds and weights bounded away from zero as in the [uniform passage theorem](smoothing-twist-crossover.md#a-uniform-passage-clock). Thus
$$
 P(t)\sim e^{\alpha(a-t)},\quad Q(s)\sim e^{\beta(b-s)},\quad
 R(m)=\sqrt{m+a},\quad S(m)=\alpha m/\beta+b,\quad
 d(m)=S(m)-(R(m)-1)^2 .
$$
The offsets are bounded. Assume $0<\alpha\le\beta$, $\beta\to\gamma>0$, $\beta-\alpha\to0$, $b_n\to\infty$, $d(b_n)\to-\infty$ and $2\beta b_n\sim\log n$. Use $R=R(b_n)$, $E=e^{\beta d(b_n)}$. Then $d(b_n)=o(b_n)$ and $E=n^{-o(1)}$ tends to zero.

Let $H_n$ be the maximum projection of the positions through step $n$, with independent letters and fixed parameters within each row. For $\sigma=1$ take all the compactness, density, regularity and starting hypotheses of that passage theorem, and $C(b_n)=n$ for its integral clock. Then
$$
 \sup_{|\theta|\le\pi}\left|
 \frac{2R}{E}\big(H_n(\theta)-\min H_n\big)
 -\frac1\gamma e^{-\gamma R\theta^2}\right|
 \xrightarrow{\mathbb P}0.                                      \tag{1}
$$
In particular **every** maximizing direction has circular error $o_{\mathbb P}(R^{-1/2})$. Comparing the values at zero and at distance at least $\epsilon/\sqrt R$ proves this for every $\epsilon>0$.

More generally for either sign keep the exterior assumptions and suppose
$$
 \max_{0\le j\le n}|Z_j|^2-R^2=O_{\mathbb P}(1).                \tag{2}
$$
Then (1) holds with $G_n=\sigma H_n$ in place of $H_n$. For negative sign the minimum of the original support finds the ray. This implication uses independent letters, the uniform local bounds and localization. For positive sign the [Gumbel limit](smoothing-twist-crossover.md#a-uniform-passage-clock) gives a tight maximum level about $b_n$ and $2\beta b_n\sim\log n$. On the circles $t=R^2\pm L$, the level is uniformly $b_n\pm L+o(1)$ by the estimate below. Outside a fixed core, $P(t)$ and $Q(s)$ both decrease as $t$ increases on each ray. Bracketing the maximum level by the two circles therefore gives (2).

### Radial comparison

Fix $m=b_n+O(1)$. Invert the **actual** slow tail at $P(r^2)=e^{-\alpha m}$. Uniformly $r^2=m+a+o(1)$, $r/R\to1$, and $d(m)=d(b_n)+o(1)$ by $d'=\alpha/\beta-1+1/R(m)$. On this circle
$$
 Q(s)/P(r^2)= E e^{-2\beta r(1-\cos\phi)}(1+o(1))
$$
uniformly on the entire circle. On a fixed enlarged collar $|t-R^2|\le C$, the fast to slow ratio is $O_C(E)$, $V>0$ and $u_t=1+o(1)$ since $s_t=1-\cos\phi/\sqrt t$. At $t=r^2+O(E)$ the derivative of $V/e^{-\alpha m}$ in $t$ is $-\alpha+o(1)$. Bracket by $r^2\pm C' E$ and use the mean value theorem. The unique collar solution satisfies
$$
 \frac{t_m(\phi)-r^2}{E}
 =\frac{\sigma}{\alpha}e^{-2\beta r(1-\cos\phi)}(1+o(1))
 =\frac{\sigma}{\gamma} e^{-\gamma R\phi^2}+o(1).             \tag{3}
$$
The last error is absolute and uniform. Use Taylor expansion on bounded $\sqrt R\phi$ and $1-\cos\phi\ge 2\phi^2/\pi^2$ outside. Replacing the slow inverse by $m+a$ in the subtraction could leave a tail error much larger than $E$.

Taking the square root gives a radial perturbation $B(\phi)=\sigma E e^{-\gamma R\phi^2}/(2\gamma R)$ within $o(E/R)$. Its periodic extension has Lipschitz constant $L=O(E/\sqrt R)$ in circular distance, including across the seam. The angular loss of projecting a radius at least $R/2$ from distance $z$ is at least $Rz^2/\pi^2$. Hence changing rays gains at most $\pi^2 L^2/(4R)=o(E/R)$ above the own-ray prediction, apart from the uniform error. The same upper bound applies to points inside the contour: points at radius below $R/2$ or at nonpositive projection already satisfy the bound, and all other projections increase with radius along the ray. Testing the own ray gives the lower bound. For a lower sample within mesh $\Delta$ of that ray the extra cost is at most $L\Delta+O(R\Delta^2)$ plus its radial error. These are the inequalities `support_upper` and `support_lower`. This comparison works for a trough as well as for a peak.

### Completing a turn without selecting a stopping time at the peak

Fix $L_0$ and work on the event $|\max t_j-R^2|\le L_0$. Put $W=L_0+4$. In $|t-R^2|\le W+2$ one has $u=t-a+o(1)$, $u_t=1+o(1)$, and polynomial bounds in $R$ for the coordinate derivatives. Both one-step changes in $u$ and unwrapped angle are bounded by $n^{-1/2+o(1)}$. Taylor remainders are $n^{-1+o(1)}$. Indeed both signed rotation fields have speeds $O_W(e^{-\alpha b_n})$ here and stay in a slightly enlarged collar for a unit flow. Their weighted sum is $-J\nabla V/2$ with $Jz=iz$. Its derivative on $u$ is zero and its angular velocity is $-V_t=\alpha V u_t$ at fixed angle. Thus the level drift is $n^{-1+o(1)}$ and angular drift is at least $c_W e^{-\alpha b_n}$.

At every deterministic start through $n$ with $|t-R^2|\le W$, stop at exit from the enlarged collar and use at most $N=\lceil C_W e^{\alpha b_n}\rceil=n^{1/2+o(1)}$ letters. Extend the row beyond $n$ independently for this estimate. At tolerance $n^{-1/8}$ the two centered partial sums have total failure probability at most $4\exp(-n^{1/4+o(1)})$ per block. For completeness, a centered increment bounded by $a_0$ in magnitude has conditional exponential moment at most $\cosh(\lambda a_0)\le e^{\lambda^2a_0^2/2}$ by the chord bound and the power series. Stop the product bound at the first excess, use both signs and optimize $\lambda$. This is the bounded-increment argument of [Azuma (1967)](https://www.jstage.jst.go.jp/article/tmj1949/19/3/19_3_357/_article/-char/ja). Here $Na_0^2=n^{-1/2+o(1)}$. The cumulative level drift is smaller than the tolerance. On success the stop cannot intervene, by $u=t-a+o(1)$ and the vanishing overshoot. Increasing $C_W$ supplies over $4\pi$ of unwrapped advance, even when individual angle increments have both signs. A union bound gives these estimates simultaneously with probability tending to one.

Among visited points in $|t-R^2|\le W$ let $m$ be the largest $u$. It is within $L_0+o(1)$ of $b_n$ by the physical maximum and the uniform collar comparison. All observed points are inside the filled collar contour at $m$, including the omitted smaller radii. Use the $N$ letters after a maximizing index if available, otherwise the $N$ ending there. In the latter case an earlier start below the collar would have to enter through its lower edge with negligible overshoot. In fact a rotation about one changes physical radius by at most two, so an entering point comes from radius at least $R-O(1)$ where both steps are exponentially small. The simultaneous estimate from that entrance forbids the required rise. The last block is available because $N=o(n)$ and the maximizing index then exceeds $n-N$. On the simultaneous event its starting level and every level in it are within $O(n^{-1/8})=o(E)$ of $m$, as are the levels in a block started at the maximizing index. Its unwrapped angles advance through at least one full turn with mesh $n^{-1/2+o(1)}$, regardless of individual backward jumps. With $u_t\to1$ this gives the lower samples required after (3). The union bound was over deterministic starts, so the maximizing index can depend on the whole prefix. Apply (3), then let $L_0$ increase using (2). Subtraction of the minimum of $\sigma H_n$ removes $r$ since the Gaussian at $\pi$ tends to zero. This proves (1).

### Removing an unknown origin

Support is linear in translation. This permits a simpler fit than the [moving radial bins](smoothing-edge-recovery.md#a-blind-moment-decoder). Observe projections $H_i$ in $K\ge3$ equally spaced unit directions $v_i$ in an arbitrary coordinate frame. Write bars for averages and use
$$
 \hat r=\overline H,\qquad \hat z=2\overline{Hv},\qquad
 T_i=H_i-\hat r-\hat z\cdot v_i .
$$
For any readings $|H_i-r-z\cdot v_i-B_i|\le e$, put $M=\overline{|B|}+e$. Then
$$
 |\hat r-r|\le M,\qquad |\hat z-z|_1\le4M,\qquad
 |T_i-B_i|\le5M+e .
$$
Indeed the unit directions have mean zero and second moment $I/2$, by summing the first two powers of the roots of unity. Bound each remaining coordinate by averaging absolute errors. See `readout`, which also covers weighted frames. The slow center $z$ need not be close to zero.

Apply this with $K/\sqrt R\to\infty$, $B_i=\sigma A e^{-\gamma R\theta_i^2}$, $A=E/(2\gamma R)$ and $\theta_i$ the angle to the true fast ray. The sampling proof gives $e=o_{\mathbb P}(A)$ and the mean bump is $O(A(R^{-1/2}+K^{-1}))$ by monotone quadrature on each half. A nearest bin has $|B_i|/A\to1$. Thus the largest absolute residual recovers $A$ to vanishing relative error, the relative sign with probability tending to one and the ray to $o_{\mathbb P}(R^{-1/2})$. The center error is $o_{\mathbb P}(A)$. Even $\gamma$ can be read without calibration. Divide the absolute residual at the bin nearest an angular offset $1/\sqrt{\hat r}$ from the detected peak by the peak magnitude. The ratio tends to $e^{-\gamma}$ by $\hat r/R\to1$. These conclusions concern the limit rate and the vanishing signal. They do not separate arbitrary offsets or finite-row rates. Point displacements $\epsilon$ cost at most $\epsilon$ in each support, so $\epsilon=o(A)$ preserves the result. At error $A$ the leading opposite support profiles both admit the same unperturbed disk reading.

### An obstruction for opposite signs

Even at a target with $d\to-\infty$ the positive-log chart can fail between the core and that target. Use $p=q=1/2$, $P=e^{-\alpha t}$, $Q=e^{-s}$, $\alpha\uparrow1$ from below. These are genuine speeds $2\alpha e^{-\alpha t}$ and $-2e^{-s}$ in radians, strictly decreasing in magnitude and below $\pi$. Their family including the limit satisfies the [one-point density hypotheses](../smoothing.md). For $\delta=1-\alpha$,
$$
 Q/P=e^{2x-1-\delta t}.
$$
The zero set of $V=P-Q$ is a circle centered at $(1/\delta,0)$ of radius $\sqrt{1-\delta}/\delta$. At equality of the rates it is the perpendicular bisector. It intersects **any** fixed large circle for all sufficiently small positive $\delta$. Thus no fixed exterior cutoff makes $-\log V/\alpha$ well defined everywhere in this family.

There is a direct false passage prediction, even if one tests only points with $V>0$. Fix a radius $r_0>1$ above any proposed common cutoff. For every large target $m$ in the moving family choose a start on that circle with
$$
 s=\alpha r_0^2-\log(1-e^{-\alpha(m-r_0^2)}).
$$
This lies strictly between $(r_0-1)^2$ and $(r_0+1)^2$ eventually. Then $V=e^{-\alpha m}$ and the first level hit occurs at time zero. The starting points range over a single compact. One may take $\alpha=((\sqrt m-1)^2-\sqrt m)/m$ so even $d(m)=-\sqrt m$. This refutes a uniform mean-one exponential passage assertion for that positive-log test. A passage law for a specified outer component or a physical radius remains open. In particular (2) for signed core starts has not been inferred from the positive clock.

## Exact geometry for opposing exponentials

Use exact exponential potentials. At a target $u$ abbreviate $R=R(u)$, $S=S(u)$, $d=S-(R-1)^2$, $\kappa=\alpha/\beta\in(0,1)$ and $\delta=1-\kappa$. The normalized equation is
$$
 A-B=1,\qquad A=e^{\alpha(R^2-t)},\qquad B=e^{\beta(S-s)} .
$$
Set $h=B/A$, so $0<h<1$. Since $1-h=1/A$ and $s=t+1-2x$, the full Cartesian inverse is
$$
 t(h)=R^2+\log(1-h)/\alpha,\qquad
 x(h)=R-\frac d2+\frac{\delta\log(1-h)+\kappa\log h}{2\alpha},
 \qquad y^2=t(h)-x(h)^2.                                      \tag{4}
$$
Conversely every point from (4) solves the original equation. Thus the only feasibility test is $x^2\le t$. No choice of a radial branch has been made.

Assume $t(\kappa)>0$ and $x(\kappa)\ge0$, as in the window below. Write $r(h)=\sqrt{t(h)}$ and
$$
 f(h)=2(R-r(h))+\frac{\delta\log(1-h)+\kappa\log h}{\alpha}.
$$
Then $2(x-r)=f-d$. The forward support of the **entire** level has two reflected maximizers exactly for $d>f(\kappa)$. At equality one point on the axis wins. Below equality the unique winner is at the forward axis root with $h<\kappa$.

In fact $x'=(\kappa-h)/(2\alpha h(1-h))$. The strict tangent bound `coord_tangent` also follows directly from $\log z\le z-1$. When $\kappa$ is feasible it uniquely maximizes $x$ in the ratio variable. Otherwise $x-r$ crosses zero once on $(0,\kappa)$ by strict increase and its left limit $-\infty$. Every later feasible point has smaller radius than that root, excluding any competing component. Lean's `threshold` proves existence and the strict split criterion, and `forward_support` gives the full ordinate equation. In particular at a split the exact squared ordinate is
$$
 y_*^2=(d-f(\kappa))\,[r(\kappa)+x(\kappa)]/2 .                \tag{5}
$$
The axis root can persist after loss of its support status. Indeed
$$
 f'(h)=\frac{\kappa-h(1-1/r(h))}{\alpha h(1-h)}
$$
is strictly positive at $\kappa$. The next stationary value, when present, governs the radial fold.

A separate Cartesian test works whenever there is a nonnegative supporting abscissa, even without assumptions on $t(\kappa)$. At fixed $x$, maximize $A-B$ over $v=y^2\ge0$. Write $A_0,B_0$ for the values at zero ordinate. The ratio $(B_0/A_0)e^{-(\beta-\alpha)v}$ decreases strictly, and the derivative in $v$ is $\beta A(B/A-\kappa)$. Hence the maximum $M(x)$ occurs exactly at
$$
 v(x)=\max\left(0,\frac{\log(B_0/A_0)-\log\kappa}{\beta-\alpha}\right).
$$
For $x\ge0$, $M$ is strictly decreasing to zero. At any fixed $x$, the ratio tends to zero as $v$ grows, so some ordinate gives $A-B>0$. In the interior its derivative is $-2\alpha x A+2\beta(x-1)B=-2\alpha A$. On the boundary the same partial derivative is negative, using $B/A\le\kappa$ for $x\ge1$ and the two signs for $0\le x\le1$. At a switch the partial derivative in $v$ vanishes, so the formulas agree. The limit follows from $0<M\le A_0$. Thus $M(0)\ge1$ is necessary and sufficient for nonnegative support, and the unique nonnegative solution of $M(x)=1$ gives that support with ordinates $\pm\sqrt{v(x)}$. This independent test also avoids solving for any radial fold.

### The radial fold and the first finite corrections

Assume $R\to\infty$, bounded offsets, $\alpha,\beta\to\gamma>0$ and
$$
 D_R=-\alpha R d-\log R\to D\in\mathbb R .
$$
Set $m_R=R^2\delta-2R=b-\kappa a-1-d=O(1)$, $c=R(1-h)$, $L=\log(R/c)$, $r=\sqrt{R^2-L/\alpha}$. On the ray of angle $\phi$ the equation is exactly
$$
 D_R=F_R(c)-2\alpha R r(1-\cos\phi),\qquad
 F_R(c)=-\alpha R f(1-c/R)-\log R
 =-\log c+\frac{m_R L}R-\kappa R\log(1-c/R)
   -\frac{L^2}{\alpha(R+r)^2}.                                \tag{6}
$$
The last term comes from rationalizing $R-r$. Uniformly on compact intervals of $c>0$, through two derivatives,
$$
 F_R(c)=g(c)+\frac{m_R L+c^2/2-2c}{R}
          +O((\log R)^2/R^2),\qquad g(c)=c-\log c .
$$
This follows by Taylor expansion of the logarithm with $c/R$ bounded away from one, and $r'=1/(2\alpha c r)$. The stationary point near one and the support ratio have coordinates
$$
 c_f=1+(1+m_R)/R+O((\log R)^2/R^2),\qquad
 k=R(1-\kappa)=2+m_R/R .
$$
Indeed $F_R'=0$ means $c-k+(R-c)/r=0$. The two finite scaled thresholds are therefore
$$
 \begin{aligned}
 D_f=F_R(c_f)&=1+\frac{m_R\log R-3/2}{R}
                         +O((\log R)^2/R^2),\\
 D_*=F_R(k)&=2-\log 2+
 \frac{m_R(\log(R/2)+1/2)-2}{R}+O((\log R)^2/R^2).
 \end{aligned}                                                \tag{7}
$$
These are tests evaluated with the actual parameters of each row. Increasing $d$ decreases $D_R$. The forward support splits for $D_R<D_*$, while the on-axis exterior roots disappear only for $D_R<D_f$. The equality cases use the exact functions. For example, $m_R=1$ and $D_R=2-\log2$ eventually give a split. With $m_R=0$ the same limiting test gives a single winner.

For clarity the radial assertion refers to $0<Y=R^2-t<C\log R$ with $C$ fixed sufficiently large. On any ray the right side of $d=f(h)+2r(1-\cos\phi)$ has derivative in $Y$
$$
 \frac{\kappa}{e^{\alpha Y}-1}-\delta+\frac{\cos\phi}{r}.
$$
Its sign is that of $\kappa-h(1-\cos\phi/r)$. The initial sign is positive, and for $Y$ past $(\log R+C_0)/\alpha$ the derivative is negative uniformly for large fixed $C_0$. Before that point its derivative is $-\alpha\kappa e^{\alpha Y}/(e^{\alpha Y}-1)^2+\cos\phi/(2r^3)<0$ since the first term has magnitude at least a constant times $1/R$. Thus there is just one maximum in this collar. On axis the value at $C\log R$ lies below $d$ for $C>1/\gamma$ sufficiently large, by $2(R-r)=Y/R+O(Y^2/R^3)$. The value at zero tends to $-\infty$ as $Y\downarrow0$. This proves the exact two, double or no forward root test. Whenever the on-axis test succeeds, the same trial $Y$ works on all rays since the angular term is nonnegative. Take the first root to get the outer graph.

For $\phi=w/R$ bounded in scaled angle, the right side in (6) tends to $g(c)-\gamma w^2$ on compact positive $c$. At $D+\gamma w^2>1$ the two roots converge to the two branches of $g(c)=D+\gamma w^2$, the larger $c$ giving the outer point. This follows by bracketing the simple roots and the preceding single maximum. Below one there is no collar root, since the maximum occurs at $c\to1$ by the derivative test. Thus for $D<1$ a forward angular gap has limiting half-width $\sqrt{(1-D)/\gamma}$ in $w$. The unrestricted interior of the disk is outside this assertion. The inverse branches can also be written as $-W_0(-e^{-x})$ and $-W_{-1}(-e^{-x})$ at $x>1$, in the [DLMF convention](https://dlmf.nist.gov/4.13). Only elementary monotonicity is needed here.

### Tilted support, including a gap in the radial graph

Let $H$ denote the support of the whole exponential level. For bounded $w$, uniformly,
$$
 \begin{aligned}
 2R(H(w/R)-R)+\frac{\log R}{\alpha}
 &\longrightarrow
 \max_{z:\,D+\gamma z^2\ge1}
 \left[\frac{\log c_+(D+\gamma z^2)}{\gamma}-(z-w)^2\right],
 \end{aligned}                                                 \tag{8}
$$
where $c_+(x)\ge1$ solves $g(c)=x$. For $D>1$ this also holds for the filled outer graph. The signed ordinate $z$ in this formula is in original length units. The limiting formula continues to hold for $D\le1$ without filling the angular gap.

To justify optimization, write $x_*=x(\kappa)$ and $x=x(1-c/R)$. The loss is
$$
 J=2\alpha R(x_*-x)
   =k\log(k/c)+(R-k)\log((R-k)/(R-c))
   \ge c-k-k\log(c/k).
$$
The inequality uses $-\log v\ge1-v$, formalized as `coord_loss`. For $c$ in a compact subset of $(0,\infty)$,
$$
 2R(x-R)+\log R/\alpha\to [D-g(c)+\log c]/\gamma,\qquad
 y^2\to[g(c)-D]/\gamma,
$$
by (4) and (6). The second identity uses $(r-x)(r+x)$, valid algebraically even with a negative squared ordinate. A fixed $c$ with $g(c)>D$ supplies a feasible competitor with bounded centered score. For any feasible point, $|x|\le R$, $|x_*|\le R$ for large $R$ and $t(k)-x_*^2=O(1)$, writing $t(k)$ here in the scaled coordinate. Hence
$$
 y^2\le O(1)+\alpha^{-1}\log(c/k)+J/\alpha=O(1+J)
$$
by the loss inequality. After tilting, the difference from the centered axis score at $x_*$ is at most $-J\cos(w/R)/\alpha+O(1+|y|)$. A fixed feasible competitor with bounded centered score then forces a maximizer to have bounded $J$, since the linear loss dominates the square-root bound for the tilt term. Hence $c$ lies in a compact subset of $(0,\infty)$. This avoids any assumption about other components of the level.

Passing to limits gives the upper bound in (8), since for each ordinate the larger branch gives the larger abscissa. Conversely use the larger branch at every point with $D+\gamma z^2>1$, choosing the sign of $y$ to match $z$. Boundary points follow by approximation. The objective tends to $-\infty$ at infinity. Uniformity on bounded $w$ follows by the same argument on any convergent sequence of tilts, using compact localization. For $D>1$ the larger branch is realized on the outer graph by the radial comparison with $\phi=z/R$. Filling its interior cannot enlarge support beyond its boundary.

At $w=0$ the objective multiplied by $\gamma$ is $2\log c-c+D$. Its unique free maximum is at two and it strictly decreases for $c>2$ (`gain_max` and `gain_lt`). Write $D_0=2-\log 2$. For $D<D_0$ the limiting forward value is $(D-2+2\log2)/\gamma$ from ordinates $\pm\sqrt{(D_0-D)/\gamma}$. For $D\ge D_0$ the value is $\log c_+(D)/\gamma$ from zero alone. In particular (5) gives the squared-ordinate limit even below the radial fold.

A clipped turn can lose both maxima. For $1<D<D_0$, keep only $|R\phi|\le a$ about zero, with $0\le a<\sqrt{(D_0-D)/\gamma}$. The centered forward limit then becomes $\log c_+(D+\gamma a^2)/\gamma-a^2$, strictly smaller. Indeed the branch is increasing and the objective in $c$ increases up to two. Uniform convergence also covers nonempty meshes converging to this interval in Hausdorff distance in the scaled angle $R\phi$, with positions accurate to $o(1/R)$. Keeping either maximizing side alone suffices for the forward value.

### Fourth-order contact at the exact transition

Set $D_R=D_*$ at a fixed sufficiently large radius. In the variable $c$, $x'(k)=0$ and $x''(k)=-1/(2\alpha k(R-k))$. Also $(y^2)'(k)=1/(\alpha k)$ since $x'(k)=0$. Inverting locally gives
$$
 x=x_*-\frac{\alpha k}{4(R-k)}y^4+O_R(y^6).
$$
The unique supporting point on the compact level forces small-tilt maximizers into this neighborhood. Comparing with $y=0$ first bounds $|y|=O_R(|w|^{1/3})$ by the quartic loss. Put $A_R=\alpha R k/(2(R-k))$. Then
$$
 2R(H(w/R)-H(0))
  =\frac{3}{(16 A_R)^{1/3}}\,|w|^{4/3}+O_R(w^2).
$$
Indeed the leading optimization is $2wy-A_Ry^4$ at $2A_R y^3=w$, with strict inequality elsewhere by `quartic_max`. As $R\to\infty$, $A_R\to\gamma$. The limit profile at $D=D_0$ gives the same coefficient directly. There $c_+(D_0+\gamma z^2)=2+2\gamma z^2+O(z^4)$, so its untilted loss is $\gamma z^4+O(z^6)$. The finite formula requires exact tuning. Equality of limiting thresholds alone does not imply fourth-order contact at any finite radius.

### Sampling a regular outer level

There is a local random statement also at fixed limiting $D>1$. Start **on the outer contour**, with the same exact exponential exterior and positive letter weights bounded away from zero. In $\lceil C e^{\alpha u}\rceil$ independent letters for sufficiently large fixed $C$, the sampled support differs uniformly from that contour's support by $o_{\mathbb P}(1/R)$. Thus (8) applies to that short observation in the sense of a single completed turn. This does not estimate the probability of arrival from the core.

Here are details of the uniform collar needed for this claim. With fixed row parameters, changing the level by $\eta$ changes $D_R$ at bounded derivative, since $d'=-\delta+1/R$ and $R'=1/(2R)$. A sufficiently small fixed level collar stays above the radial fold by a fixed scaled margin. Choose $c_0>1$ close enough to one that $g(c_0)$ lies below the scaled levels throughout. By (6), the first root on every ray has $c\ge c_0$ and $Y=O(\log R)$. At such roots
$$
 u_t=\frac{1-h(1-\cos\phi/r)/\kappa}{1-h}
     =1-\frac{h}{\kappa c}\left(R\delta-\frac{R}{r}\cos\phi\right).
$$
For $c$ bounded the equation forces $1-\cos\phi=O(R^{-2})$ by (6), so $u_t=1-1/c+o(1)$. For large $c$ the correction is $O(1/c)$. Thus $u_t$ is uniformly bounded above and below by positive constants. The graphs at the two level endpoints enclose a tube of uniformly positive thickness in squared radius at fixed angle. Their intervening graphs foliate it by the implicit function theorem and monotonicity in level. The ratios $P/V=1/(1-h)$ and $Q/V=h/(1-h)$ are $O(R)$. Derivatives of fixed order of the log chart and inverse are polynomially bounded there, also in a slightly larger such tube.

As in the preceding stopped proof, jumps are at most a polynomial times $e^{-\alpha u}$, drift errors a polynomial times $e^{-2\alpha u}$ and the angular drift is bounded below by a constant times $e^{-\alpha u}$. A single step from the tube stays in the slightly enlarged tube by the derivative bounds on the bounding graphs and the exponentially small displacement. The centered sums stay within $e^{-\alpha u/4}$ with probability tending to one, the stop cannot intervene and the orbit sweeps the contour with exponentially fine mesh. This gives the stated support precision. At the fold itself the radial derivative vanishes and the mean rotational field vanishes on axis. This proof loses its uniform angular drift bound.

The scaled fold can also move under very small relative tail errors. For example take a fast potential $Q(s)=e^{\beta(b-s)}(1+s^{-1/4})$ far out. The induced speed $-Q'$ has the required leading equivalent and ordinary smooth bounds. On the logarithmic collar at the forward ray its extra logarithm is asymptotic to $R^{-1/2}$, shifting $d$ by about $R^{-1/2}/\beta$ and the scaled test by order $\sqrt R$. The finite exponential corrections do not follow from uniform $1+o(1)$ equivalents. This issue is absent in (3), which uses the exact slow baseline and a vanishing fast fraction.

## Reproduction and remaining tests

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing.SignedCapCheck
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/SignedCap.lean
~~~

The [script](../../scripts/smoothing/SignedCap.lean) uses floating-point arithmetic on deterministic contours. For $b_n=R^2$, $\beta=1$, $a=b=0$, it sets $\alpha=((R-1)^2+d)/R^2$ and solves for $(t-R^2)/E$ directly. At each of 65 angles $\sqrt R\theta=0,1/16,\ldots,4$ it tests 33 nearby rays, including the own ray. The table gives the largest absolute discrepancy of these grid scores, centered at the slow radius and scaled by $2R/E$, from the signed unit Gaussian. It is no bound for the continuous maximization. Direct subtraction of radii in machine precision loses the signal in the first regime.

| $R$ | $d=-R$, positive | $d=-R$, negative | $d=-\log\log R^2$, positive | $d=-\log\log R^2$, negative |
|---:|---:|---:|---:|---:|
| 16 | .224880 | .224880 | .051815 | .285935 |
| 64 | .048912 | .048912 | .026675 | .102575 |
| 256 | .011842 | .011842 | .035301 | .056682 |
| 512 | .005890 | .005890 | .034418 | .046627 |

For the fold test $\beta=1$, $m_R=1$ and $d$ varies through the fast offset. Bisection of the stationary equation and evaluation at $k$ give the next table. The last two columns use a local grid in $c-k$ for the scaled support increment divided by $|w|^{4/3}$ at $w=10^{-6}$, and the finite prediction.

| $R$ | $D_f$ | $D_*$ | cusp grid | finite coefficient |
|---:|---:|---:|---:|---:|
| 32 | 1.054708 | 1.340896 | 1.184354 | 1.184414 |
| 128 | 1.025600 | 1.327130 | 1.188945 | 1.189005 |
| 512 | 1.009203 | 1.314710 | 1.190105 | 1.190163 |
| 2048 | 1.002986 | 1.309501 | 1.190395 | 1.190454 |

At $R=2048$ both first-correction errors in (7) are below $5\cdot10^{-6}$. At $R=2048$ and $D_R=.85,1.12,1.5$ the absolute supporting ordinates are $.678196,.435530,0$, while only the first trial misses the outer axis. For each of the twelve support trials the independent Cartesian maximum agrees with one within $10^{-5}$, its absolute ordinate agrees with the ratio method within the same tolerance and offsets $\pm 0.001/R$ bracket one. These controls test the geometry. The law of the random maximum is outside the experiment.

The next passage test is to distinguish outer-component entry from a visit near the inner zero circle, and to measure crossing times conditioned on the incoming side. For a directional instrument, compare complete and clipped angular sweeps at $1<D<2-\log2$, first measuring loss of one maximizer and then loss of both. For more general tails a useful next target is the normal form with a measured logarithmic ratio error of order $1/R$ retained in the scaled gap.
