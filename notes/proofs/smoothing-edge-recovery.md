# Recovering the fast center from unordered pictures

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Take the two random smooth twists of the [moving-edge theorem](smoothing-random-extremes.md#the-point-cloud-and-the-centers) at distinct centers $z_0,z_1$. Under its unequal-rate assumptions, a single sequence of exact prefix pictures $C_n=\{Z_0,\ldots,Z_n\}$, with its horizon $n$ supplied, almost surely determines $z_0,z_1$, the two rates in physical units, the relative turn sign and the weighted amplitude ratio $q|c_1|/(p|c_0|)$. Within a picture, the decoder only uses point positions. This includes a negative fast twist when the stated minimality and exterior hypotheses hold. The estimates below give a finite precision test for the radial measurements.

[EdgeRecovery.lean](../../TDCSG/Smoothing/EdgeRecovery.lean) proves the finite first-moment inverse, its iterated error bound, the signed peak and direction inequalities, opposite-sign overlap and the physical amplitude scaling. [EdgeRecoveryCheck.lean](../../TDCSG/Smoothing/EdgeRecoveryCheck.lean) imports the public module and tests a four-direction fit. The probability, radial chart and bin geometry used to obtain the finite model from actual pictures are proved below in writing.

## The exterior signal and the scale of the picture

Use physical lengths throughout and put $d=|z_1-z_0|>0$, $v_*=(z_1-z_0)/d$, $0<\alpha<\beta$. Use the orientation sign of the slow twist for the potential, so its slower coefficient is $|c_0|$ and its faster coefficient is $\sigma|c_1|$, where $\sigma=\operatorname{sgn}(c_0c_1)$. This leaves the geometric coordinates of the input untouched. Write $P(t)$ and $Q(s)$ for the resulting weighted tails, with $t=|z-z_0|^2$ and $s=|z-z_1|^2$. At a fixed far level $m$, put $P(t_0)=e^{-\alpha m}$, $r=\sqrt{t_0}$, and
$$
 B(v)=\exp[-2\beta dr(1-v\mathbin{\cdot}v_*)],\qquad
 A=\frac{q|c_1|}{\beta p|c_0|}
    \exp[-(\beta-\alpha)t_0+2\beta dr-\beta d^2].
$$
The squared radius of the level in direction $v$ is
$$
 T_m(v)=t_0+\sigma A B(v)(1+o(1))
 \tag{1}
$$
with uniform relative error in the disturbance. Indeed, $Q(r^2+d^2-2dr\,v\cdot v_*)/(-P'(t_0))=\sigma AB(v)(1+o(1))$ uniformly by the two tail equivalents. The exterior radial derivative of $P+Q$ divided by $P'$ converges uniformly to one in $|t-t_0|\le 1$, and the fast tail divided by $|P'(t_0)|$ tends uniformly to zero there. Bracketing and the mean value theorem give $T_m-t_0=o(1)$. The logarithmic derivative of $P'$ is bounded, so on the shorter bracket between $t_0$ and $T_m$ the total derivative divided by $P'(t_0)$ tends uniformly to one. Applying the mean value theorem again gives (1). Because $P(t_0)$ uses the actual slow tail, its approximation error does not enter the signal.

For dimensionless center separation one, the rates are $\alpha d^2,\beta d^2$, the radius is $r/d$ and the angular amplitudes are unchanged. Equation (1) in physical units multiplies the resulting squared-radius amplitude by $d^2$. The coefficient $2\beta dr$ and exponent are invariant under this change. The radial displacement in length units at the peak is $(1+o(1))A/(2r)$.

Let $m=m_n=\max_{j\le n}u(Z_j)$ in the exterior level coordinate $u=-\alpha^{-1}\log(P+Q)$, boundedly extended inside the core. The filled-disk result gives the bounding-box center $c_n=z_0+o(1)$. If $h_n$ is the average of the two coordinate half-widths, it gives
$$
 h_n=\sqrt{\log n/(2\beta)}+d+o(1),\qquad
 t_0\sim m_n\sim \frac{\log n}{2\beta}.
$$
The level estimate follows from the high level hitting bounds in the moving-edge proof or from the radius relation and the largest physical radius. In particular $A=n^{-(\beta-\alpha)/(2\beta)+o(1)}$. The exponent is strictly between zero and one half. The box center and half-widths are unordered readings, and the horizon need not equal the cardinality of the point set.

## Sampling near the actual largest level

There is almost surely a completed turn in the picture within $o(A)$ in level of its actual maximum. Here is the prefix argument, including the possibility that the maximum occurs near the picture's deadline. We use $O_*(e^{ck})=O(e^{ck+C\sqrt k})$ on a bounded-width exterior band.

On the collar $[k-2,k+3]$, one-letter level increments are $O_*(e^{-\beta k})$. Along the slow flow only the fast tail can change, and its derivative in the flow direction divided by the total potential is $O_*(e^{-\beta k})$. Along the fast flow the same increment bound follows from the fast speed and the bounded-by-polynomial level gradient. In the conditional drift the first derivatives cancel because the weighted vector field is tangent to the levels. Along the slow flow a second derivative carries another slow speed. Differentiating the logarithm also gives a term quadratic in the first derivative, so both terms are $O_*(e^{-(\alpha+\beta)k})$. The faster flow's second derivative is $O_*(e^{-2\beta k})$. For signed twists one can use the unwrapped angle increasing with the slow sign. Its conditional mean is $\alpha e^{-\alpha u}u_t$ plus $O_*(e^{-2\alpha k})$, and $u_t\to1$. Its individual increments are $O_*(e^{-\alpha k})$.

From any starting level in $[k-1,k+2]$, stop at exit from the wider collar and use $L=\lceil C e^{\alpha k}\rceil$ steps. The total predictable level drift is $O_*(e^{-\beta k})$. Azuma's inequality for the maximum of the centered sum, with level tolerance $\tau_k=e^{-(\beta-3\alpha/4)k}$, has an exponent bounded below by $e^{\alpha k/2-O(\sqrt k)}$. Thus outside a doubly exponentially small event the level remains within $\tau_k$ of its start through all $L$ steps and cannot leave the wider collar. The angle has a doubly exponentially small failure probability at any fixed positive angular tolerance. For large fixed $C$, the lower bound for its drift gives more than $4\pi$ of angular advance on this event, with exponentially small mesh. These conditional bounds apply at each deterministic start. A union bound over starts through $e^{3\beta k}$, followed by Borel–Cantelli, gives the simultaneous estimate almost surely at all sufficiently large integer $k$.

Now take $k=\lfloor m_n\rfloor$. The hitting bounds give $L<n<e^{3\beta k}$ eventually. If a maximizing point occurs at or before $n-L$, use the following $L$ steps. Otherwise use the $L$ steps ending at that point. If the latter interval started below $k-1$, its first entrance above $k-1$ has small overshoot, as increments at high levels vanish. The simultaneous bound at that entrance prevents reaching $k$ in the remaining steps. The interval therefore starts in the stipulated collar. Both cases supply a turn with $|u-m_n|\le 2\tau_k=o(A)$. In fact $\tau_k/(A\min_v B(v))\to0$. The estimate is invoked at uniform good prefixes, without applying a stopping-time inequality at the maximizing index.

In squared radius, the mesh of near-level samples can be measured separately from the exponentially small level tolerance. Through $u_t\to1$, the distance in squared radius to the boundary on each sample ray is $o(A)$. Rays about $c_n$ are also swept on the completed turn. The consecutive near-level vertices stay at distance $r-O(1)$ from both centers of the angle coordinates. The polygonal turn's angle gaps remain $O_*(e^{-\alpha k})$ when moving the angular origin to $c_n$, and its angular advance through more than one revolution supplies samples in all sectors of width comparable to $1/\log n$. In detail, the change of unwrapped angle on the interval measured about the new origin differs at the two ends by $O(|c_n-z_0|/r)$. Its largest single jump has the same exponential order as in the true angular coordinates by the displacement bound. These are separate bounds on consecutive points and their radial levels, without interpolating radii or taking a convex hull.

## A blind moment decoder

Take $K=\lceil\log n\rceil$ sectors about the observed box center $c_n$, with unit midpoints $v_i$. For small horizons one may use at least four sectors. For each trial center $c'$ let $M_i(c')$ be the maximum of $|Z-c'|^2$ over the points in the fixed sector $i$, discarding any point at the sector origin. Start at $c^{(0)}=c_n$ and set $R=(K^{-1}\sum_i M_i(c_n))^{1/2}$. A decoder may return an empty reading if a sector is empty or $R=0$. Neither condition occurs for large $n$ on the sampled turn. Iterate
$$
 c^{(j+1)}=c^{(j)}+\frac1{KR}\sum_i M_i(c^{(j)})v_i,\qquad
 j=0,\ldots,2K-1.
$$
This uses the frame in Lean with weights $1/K$ and coordinates of $v_i$. The identity for the constant mode and the two orthogonal first harmonics follows by summing the roots of unity and their squares. No center, rate or sign is provided to the fit.

For trial centers with $|c'-z_0|_1\le1$, put $w=c'-z_0$. Uniformly in such trials and all bins,
$$
 M_i(c')=t_0+|w|^2-2R\,w\cdot v_i+\sigma A B(v_i)+e_i(c'),
 \qquad |e_i(c')|\le e_n+\kappa_n R|w|_1,
 \tag{2}
$$
where $e_n=o(A)$, $\kappa_n=o(1)$, and $R/r\to1$. To see this, the lower competitor in each bin is a near-level point from the completed turn. A maximizer has true radius at least $r-O(1)$ by comparison with this point and the bound on the trial offset. Such a point's true ray differs from the bin midpoint by $O(1/r+1/K)$. At fixed true ray its squared distance to the trial center increases with the true radius for radii in this range. Thus the actual extreme contour bounds its distance from above, and the near-level point bounds the distance from below with squared-radius error $o(A)$. In these evaluations of the contour one has true radius $r+o(1)$. The angular derivative of $B$ is at most $C\sqrt r$, since $|\sin\theta|\le\sqrt{2(1-\cos\theta)}$ and $\sqrt x e^{-x}$ is bounded on $x\ge0$. Consequently angular binning costs $o(A)$ in the bump. The affine term's angular and radial errors cost $o(r|w|_1)$. First use this calculation with $r$ in place of $R$, and use its estimate at $c_n$ to obtain $R/r\to1$. Replacing $r$ by $R$ then gives (2).

Write $\mu=K^{-1}\sum_i B(v_i)$. The elementary bound $1-\cos\theta\ge2\theta^2/\pi^2$ on $[-\pi,\pi]$, followed by a Gaussian integral and midpoint quadrature with the same derivative bound, gives $\mu=O(r^{-1/2}+\sqrt r/K)=o(1)$. The constant and first moments of the affine part of (2) give $t_0+|w|^2$ and $-Rw$. With $D_j=R|c^{(j)}-z_0|_1$, the two coordinate estimates imply
$$
 D_{j+1}\le 2(A\mu+e_n)+2\kappa_n D_j .
 \tag{3}
$$
This is the finite Lean update in the scaled center variables. The approximation holds throughout the iteration for all large $n$, since $D_0=o(R)$, $2\kappa_n\le1/2$ and $2(A\mu+e_n)=o(A)$. With $2K$ iterations, the transient $2^{-2K}D_0=o(A)$ by the rate of $A$ in $n$. The final center $\hat z_0=c^{(2K)}$ has $R|\hat z_0-z_0|_1=o(A)$.

Let $\hat t$ be the mean of its envelope and $s_i=M_i(\hat z_0)-\hat t$. Then $\hat t=t_0+o(A)$, and $s_i=\sigma A B(v_i)+o(A)$ uniformly. Choose a bin $j$ with largest absolute residual and set $\hat A=|s_j|$. A midpoint within angle $\pi/K$ of $v_*$ has $B\ge1-O(r/K^2)$. Hence $\hat A/A\to1$, the sign of $s_j$ is eventually $\sigma$, and $v_j\to v_*$. The proof uses the maximum of the absolute residual in both sign cases.

The coarse readings give $\beta=\lim_n\log n/(2h_n^2)$, $d=\lim_n(h_n-\sqrt{\log n/(2\beta)})$, and $z_0=\lim_n c_n$. Then $z_1=z_0+d\lim_n v_j$, and
$$
 \alpha=\beta+\lim_n\frac{\log\hat A}{\hat t},\qquad
 \frac{q|c_1|}{p|c_0|}=\beta\lim_n \hat A\,
 e^{(\beta-\alpha)\hat t-2\beta d\sqrt{\hat t}+\beta d^2}.
$$
Use the exact limit values in the successive subtractions. The final formula needs $\hat t-t_0=o(1)$, which the fitted baseline supplies. A residual at one finite horizon and uncalibrated finite rate estimates need not resolve the ratio. This inverse supplies the weighted ratio. When the letter probabilities are known it gives $|c_1|/|c_0|$.

## Finite precision and an obstruction for the radial instrument

Here are finite conditions behind the decoder. Suppose (2) holds with $|e_i|\le e+\kappa D_j$, $\hat z_0$ remains in the trial region, and $2\kappa\le\theta<1$. Put $E=A\mu+e$. For an initial allowable error radius $H$ with $2E+\theta H\le H$, (3) maintains the trial region. After $J$ iterations,
$$
 D_J\le\theta^J D_0+2E\sum_{j<J}\theta^j.
$$
The mean estimates $t_0+|w|^2$ within $E+\kappa D_J$. In the residuals the unknown constant cancels exactly, so an admissible uniform error relative to $\sigma A B(v_i)$ is
$$
 \eta=2e+A\mu+(2+2\kappa)D_J .
$$
If some midpoint satisfies $B(v_i)\ge1-\delta$, the largest absolute residual estimates the amplitude within $\eta+\delta A$. Its sign is correct when $2\eta<A(1-\delta)$. Its direction satisfies $B(v_j)\ge1-\delta-2\eta/A$. When that last lower bound is positive,
$$
 1-v_j\cdot v_*\le
 \frac{-\log(1-\delta-2\eta/A)}{2\beta dr}.
$$
These inequalities also apply to deterministic pictures once the stated envelope and bin hypotheses have been checked.

If each picture point moves by at most $\varepsilon$, the box shifts by at most $\sqrt2\,\varepsilon$. For the squared distances of outer competitors at any allowed trial center, a point error contributes at most $(2(r+C)+\varepsilon)\varepsilon$, for a constant $C$ bounding the outer radius excess and trial offset. The moved point changes sectors, so a sharp bound on max errors within previously fixed memberships alone is insufficient. Instead, run the proof of (2) with the measured box and measured sectors. The true rays of competing points now differ from the sector midpoint by $O((|c_n-z_0|+\varepsilon)/r+1/K)$, with $c_n$ the measured center. Use this angle bound for the contour comparison itself. A near-level sweep still supplies a sample inside each measured bin if its largest angular step plus $O(\varepsilon/r)$ is smaller than the sector width. This follows by keeping the polygonal sweep away from the angle origin during the perturbation and comparing the unwrapped end angles and step sizes. Thus the extra squared-radius error is $O(r\varepsilon)$ in the relevant small-noise regime, plus the change in the stated angular error. The condition $\varepsilon=o(A/r)$ suffices for the same limiting inverse. Point deletion can lose whole sectors and is outside this perturbation model.

The squared-radius profiles $t_0\pm A B(v)$ both accept the constant observation $t_0$ at uniform squared error $A$, even with supplied baseline and direction. In physical length, put $t_0=r^2>A$. Both contour pictures can be moved to the circle of radius $r$ at distance at most
$$
 \frac{A}{\sqrt{r^2-A}+r}=(1+o(1))\frac{A}{2r}.
$$
For actual equal-baseline high contours of the signed models, (1) gives the same overlapping observation up to a relative $o(1)$ in that tolerance. Filled disks with those contours have the same obstruction by matching points along rays. Rotating the bump also gives an obstruction at this scale. The obstruction concerns the outer radial data. A perturbed full cloud could supply additional interior evidence for a finite-dimensional twist family. There is a different exact finite-data obstruction over the full class of allowed tails. A word of fixed finite length interrogates only bounded squared radii. A positive strictly decreasing logistic speed can be left exactly unchanged up to any larger radius and composed beyond it with an increasing smooth change of its squared-radius argument, affine far out. This preserves the range, positivity and strict decrease, hence the small-injective-turn minimality criterion, and maintains all exterior regularity. The slope changes the tail rate and the intercept can alter the amplitude. The given finite word and its exact point picture stay identical. Thus even exact finite pictures cannot fix the tail rates or amplitudes uniformly over this profile class.

## Replay on finite logistic words

[EdgeRecovery.lean](../../scripts/smoothing/EdgeRecovery.lean) generates actual point positions using the two smooth maps and the same fair xorshift word as the first plate-16 sample. The code uses separate sine and cosine calls when compiled with the plate's flags. It computes the theoretical scoring baseline by inverting the actual slow logistic tail at the smallest total potential in the picture. Only scoring uses the two profiles. The decoder receives the cloud and its horizon. Each unquantized reading is also checked against reversal of the input point array.

The two positive plate-16 prefixes of 39,611 and 120,000 letters give negative peaks and angle errors $81.82^\circ$ and $75.00^\circ$. Here $t_0\simeq11.76$ and the leading formula would give $A\simeq7.51$. The weak-fast-tail asymptotic does not apply numerically at this radius. To vary the scale without treating impractically large horizons as observations from that seed, the controlled replays start outside the core. At $t_0\simeq25.81$, with rates $0.25,0.9$ and direction $(0.6,0.8)$, the two signs give peaks $+0.000253$ and $-0.000262$, both about $0.87^\circ$ from the fast ray. The leading amplitude is $0.000709$. The uncalibrated peak already finds the sign and ray but is smaller by nearly a factor of three. The finite width of the bump affects the centered moments and the orbit samples also have finite level variation. Quantizing each coordinate to the nearest $10^{-5}$ preserves the sign and ray in these two replays. At grid $10^{-3}$ the positive picture reads as negative and the angular errors become $36.87^\circ$ and $143.13^\circ$. The length-resolution scale is about $7\cdot10^{-5}$. The last replay moves the outer seed farther and increases the rate gap. At $t_0\simeq74.61$ the predicted $\log A$ is $-61.98$, while the residual has log magnitude $-30.09$ and a ray error of $72.87^\circ$. The residual measures numerical error at that radius.

Reproduce with `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/smoothing/EdgeRecovery.lean`. A native replay uses `lake env lean -c` in a scratch directory under `.lake`, followed by `lake env leanc -O3 -ffp-contract=off -fno-builtin-sin -fno-builtin-cos` as in [the original plate](smoothing-random-extremes.md#finite-test-and-plate-16).

For a physical instrument, the next discriminator is a sweep over the radius and rate gap with geometry held fixed, using sufficiently precise point coordinates and a separate control made from the exact implicit level contours. It would measure how much error comes from the level approximation, angular sampling and moment removal of the broad part of the bump. The finite deterministic inequalities can also test photos from an explicit family of returning words once those words give the necessary radial coverage and near-level accuracy. For spin or passage readouts, signatures that accumulate a signed turn or calibrate a waiting-time law use observations absent from the unordered picture.
