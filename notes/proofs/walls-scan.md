# Reading a seed with one returning word

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A signed turn records whether the current point is in its closed disk,
including the rim and the centre. Outside the disk the point stays
in place. Errors in this article affect observations
only. Write $D$ for the closed union, $S=2\sqrt{4-\sqrt5}$,
$R=\sqrt{3+\varphi}$, $\varphi=(1+\sqrt5)/2$, $\tau=1/\varphi$.

## Checked results

| Module in namespace `TDCSG.Scan` | Guarantee |
| --- | --- |
| [ScanBasic](../../TDCSG/Walls/ScanBasic.lean) | `bits` records the actual word. A common prefix record preserves distance (`dist_eq`). If one path passes every test, `replay` forces the other to follow the unrestricted rotations. `apply_schedule` undoes every excursion globally. |
| [Scan](../../TDCSG/Walls/Scan.lean) | For fivefold $r>0$, one predetermined globally returning word per tolerance resolves every pair in $D$ exactly when $r\ge S$ (`finite_scan_iff`). Below $S$, `blind_ball` gives an open ball with identical responses to every word. |
| [ScanArea](../../TDCSG/Walls/ScanArea.lean) | At any common order and $r>0$, every fixed $N$-letter word has a constant record on a closed ball of radius $r/(4N+2)$ inside $D$ (`constant_ball`). Every deterministic record decoder incurs at least that error somewhere (`decoder_lower`). No return assumption. |
| [ScanLift](../../TDCSG/Walls/ScanLift.lean) | At fivefold $r\ge S$, `coarse_routes` routes each whole coarse record class into a given open ball about any open-union point. `lift_scan` converts **any** local word $v$ into a globally returning one of length at most $C(N+\operatorname{length}(v)+1)$. For each pair, at least $N$ bits differ or the score is at least the local Hamming distance on a routed pair at the original separation. |

Build with `lake build TDCSG.Walls.ScanArea TDCSG.Walls.ScanLift`.
These imports expose all four modules. The positive-radius restriction
matters since at zero the two singleton disks already distinguish their centres.

**Uniform separation.** If every finite menu failed, concatenate its
words with their inverses and pick a pair at distance at least the
tolerance with the same record. Take an ultrafilter along increasing
menus. [Uniform access](walls-uniform-access.md) sends the first seeds
by one word to a limit in the open union, off the necklace at equality.
Take the second limit after that same word. Distinct limits admit a
[strict separator](walls-uniform-separation.md) whose unrestricted
action sends the second outside $D$. Its slack makes all its turns
active eventually on the first seeds. The menu eventually includes the
access word followed by the separator, so replay puts actual endpoints
of the second seeds outside $D$, impossible. Equal limits contradict
preserved separation. The converse uses the [common signature ball](walls-spin-sites.md).

**Area.** Before each letter exclude the pullback by its physical prefix
of the closed band $r-h\le d\le r+h$ about the next centre. Every such
preimage has area $4\pi rh$ by [area preservation](../../TDCSG/Walls/MeasureTransport.lean).
For $h=r/(4N+2)$, $(r-h)^2-4Nrh=h^2>0$. Some point of the open
left disk of radius $r-h$ escapes all exclusions. Its whole closed
$h$-ball follows matching branches by induction. Two antipodes force
the decoder bound. This counts first disagreements. Once records split,
a later turn can change the distance abruptly. For blocks of bounded
length returning globally, a uniform seed in a half-radius disk and
its translate by $h$ yield $O(N|h|)$ expected differing bits. For
$0\le t\le N$, take $|h|=c(t+1)/N$ with $c$ small, so some pair
differs in at most $2t$ bits and admits a common corrupted record.
This gives a lower bound of order $(t+1)/N$ with $t$ substitutions. For general
words that stronger converse remains open.

**Routes.** The same access argument followed by a strict translation
to the desired open patch proves `finite_routes`. Use the half-radius
ball and include all routes with their reverses in a fixed coarse
experiment resolving pairs to half the radius. Equal coarse records
preserve distance along every route. Thus the route chosen for one
representative works on its entire class. Repeat the coarse experiment
$N$ times, then run every route followed by $v$ and undo both. If the
coarse records disagree there are already $N$ differing bits. Otherwise
one of the copies of $v$ compares the routed pair.

## Quantitative construction in writing

The following arguments use the checked reductions above. The finite
local scan, noise guarantees and adaptive rates are written proofs.
Constants may depend on the fixed radius $r\ge S$.

**Two local cuts.** Put $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$ and
$M=2E\mathbb Z[\zeta]$. In a neighbourhood of $z=-E$ the
[cloud theorem](walls-star-code.md) realizes each small translation
in $M$ by one word with slack throughout that neighbourhood.
Take $e=E/|E|$. On the arc of the left rim inside the open right disk
choose two points $P_i$ off the necklace with independent outward
normals transverse to $e$. Dense module translations and the
[strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean)
send them by translations to $Q_i$ near $z$, off the necklace.
The inverses work on fixed neighbourhoods of $Q_i$.

Choose $ae=2E\tau^j$ sufficiently small compared with both inverse
neighbourhoods and the common translation radius. Here $a>0$ and
$\tau=\zeta+\zeta^4$. Both $ae$ and $-\tau ae$
are available. Add $a$ modulo $L=(1+\tau)a$ in $[-L/2,L/2)$
starting at zero. These two steps implement the orbit, independently
of the seed. Now fix small $u_i\in M$ taking $z$ arbitrarily close to
$Q_i$. From $x+te$ translate by $u_i$, use the inverse word to reach
$P_i+(x+te+u_i-Q_i)$, test the left disk and reverse the excursion,
including the test. Take the approximation error $|z+u_i-Q_i|$
small compared with $a$, then take the patch radius smaller still.
This keeps the approach words valid with slack and places both
crossings away from the two ends. Retrace the advances at the end. Every spelling has fixed cost per sample.

For $x$ near $z$ each cut has one crossing $t_i(x)$ in the interval
interior. Its derivative is $-\nu/(\nu\cdot e)$ for the local rim normal
$\nu$. The two rows stay close to a fixed invertible matrix, so by
integrating along segments on a small ball,
$\max_i |t_i(x)-t_i(y)|\ge c|x-y|$. Strictly between such crossings
the bits differ. The sign of the derivative of squared distance in
$t$ is constant on the scan interval for each cut, so a tie at either
crossing is resolved consistently by the closed-disk test.
Use the largest Fibonacci length $m\le N$, so
$m\ge N/2$. The rational convergent of $a/L=\tau$ with denominator
$m$ permutes a uniform grid and moves each sample by at most $1/m$
of a period. An interval of fractional length $\ell$ thus gets
$m\ell+O(1)$ visits, including the cyclic seam. The checked lift
and bounded diameter of $D$ give length $O(N)$ and score at least
$cN|x-y|-C$. Nearest-record decoding after $t$ substitutions yields
error $O((t+1)/N)$ by the Hamming triangle inequality. Indeed, choose
a seed for each attainable record. Any closest record to the received
bits is at distance at most $2t$ from the true record. An inverse
letter can also be spelled by four forward turns, retaining the first bit.

**Protected parity.** For each cut separately output the running XOR
of the true probe bits, starting afresh. One implementation uses a
protected classical bit. A controlled [full fifth power](../../TDCSG/Physics/HolographyDisk.lean)
changes the relative sign of two arms on precisely the active disk and
returns the position. For classical seeds read the two orthogonal signs
nondestructively and reverse all controlled operations at the end.
The model assumes reliable memory, controls and physical comparisons.
It gives no coherence guarantee for superpositions of seeds.

Before taking parity, disagreements on each cut are exactly visits
to a half-open interval.
If $|x-y|\ge C/N$ with $C$ large, the better cut has $k\ge4$ visits
and $k\ge m\ell/2$. A gap $j$ between visits satisfies
$\ell\ge\|j\tau\|_{\mathbb R/\mathbb Z}\ge1/(3j)$ by multiplying
$j\tau-b$ for nearest integer $b$ by $-j\varphi-b$.
Cumulative signs differ on alternating gaps, hence at least
$\lfloor k/2\rfloor/(3\ell)$ times. Retain the repeated coarse outputs
too. This gives linear distance beyond $C/N$, tolerating a small fixed
fraction of adversarial output substitutions. The area lower bound
still applies to any deterministic processing of a fixed record.

**Counting transcripts.** A branch pulls each test back to a circle
centred at a cyclotomic integer with conjugate size at most $2N+1$.
Only centres in a fixed bounded region can affect $D$. The norm of a
nonzero difference gives separation at least $1/(4N+2)$, hence $O(N^2)$
centres. Inserting circles creates $O(N^4)$ faces, edges and vertices
in total, including uncut circles. By induction each stratum fixes
all bits, even at tangencies. The same universe covers every exact
adaptive branch of depth at most $N$. For protected parity and
independent flips of rate $p<1/2$, a binomial tail against each distant
record and a union bound give failure at most $C N^4 e^{-c_p N}$ for
error above $C/N$. Choose one representative per attainable record.
No efficient enumeration is assumed.

## Adaptive refinement in writing

Use the coarse record to choose a route into a small patch about zero.
On that class its bits specify a single affine isometry. Undo it for
the estimate and reverse the actual route on exit. Select two unit
normals with positive horizontal component and slopes $\pm 2\sqrt2\sin(2\pi/5)/4$.
The left rim point $P_i=-1+r\nu_i$ lies in the open right disk
since $r(\nu_i)_x>1$. Perturb the rational factor slightly if
necessary to miss the finite necklace.

**Rounding.** For $0\ne v\in M$, the [calibrated product](critical-projection-height.md)
after clearing the fixed rational denominator gives
$|\nu\cdot v|\,|v|\,|v^\star|^2\ge c$ for either normal. Indeed the two
opposite-sign factors, up to a common fixed scale, have the form
$X\pm\sqrt2 Y$ with $X=v+\bar v$ and
$Y=-a(\zeta-\bar\zeta)(v-\bar v)$ for rational $a$ near $1/4$.
Both $X,Y$ are real cyclotomic numbers. Their product expression
$X^2-2Y^2$ is nonzero since $\sqrt2\notin\mathbb Q(\zeta)$ and
$X,Y$ cannot both vanish. Clearing denominators gives a real
cyclotomic integer with conjugate bounded by $C|v^\star|^2$.
Take its quadratic norm and bound the other factor by $C|v|$. Scale the rank-four lattice
in normal, tangent and two internal directions by
$(N^2T,1/T,1/N,1/N)$, $NT\ge1$. Covolume stays fixed and scaled
length $b$ bounds the product by $Cb^4$. A uniform shortest length
forces uniform covering radius since the Voronoi cell contains a
fixed ball and its volume bounds the height of any cone over a central
section of that ball. Thus any target $d$ admits a translation $v$
with normal error $O(1/(N^2T))$, total error $O(T)$ and internal
norm $O(N)$. Fixed small $T$ gives inverse-square scalar precision on
interior targets, sharp by [quadratic counting](walls-depth-window.md)
and pigeonholing. For a curved rim take $T=N^{-2/3}$.

**A comparison.** Fix a central depth radius below $r-R$, then
strict translations from the two rim points to small $Q_i$ near zero.
Choose the patch and initial tolerance small compared to all slacks.
For estimate $u$, scale $\delta$, threshold $|s|\le3\delta$, round
$d=Q_i-u-s\nu_i$. The [strict depth theorem](../../TDCSG/Walls/DepthWindow.lean)
gives length $O(N)$ with common slack. The translation class forces
slope one. Hence the word works throughout the patch, even at a
wrong estimate. Apply the inverse fixed translation from $Q_i$, test
and return. For $h=x-u$, squared radius excess is
$$
2r(\nu_i\cdot h-s)+|h|^2+
O(\epsilon\delta+\sqrt{\epsilon\delta}|h|).
$$
Here $N$ is a large fixed multiple of $\delta^{-3/4}$ and the initial
tolerance is small. Inside $|h|\le\delta$, fine fixed meshes in
$s/\delta$ for both normals refine error to $\delta/2$. Halve
repeatedly. The geometric cost sum yields $O(N^{-4/3})$ error at
total cost $O(N)$. The transcript count gives only an inverse-square
lower bound by planar packing.

**Incorrect adaptive outputs.** A candidate $y$ within $\delta$ of
$u$ consistent with two honest grids implies $|x-y|\le\delta/2$
even when the current estimate is wrong. Indeed opposite answers at
$\pm3\delta$ imply
$|h|\le C(\delta+|h|^2+\sqrt{\epsilon\delta}|h|)$ by inverting
the two rows. The small fixed patch absorbs the last terms. Now the
mesh comparison applies to both $x$ and $y$.

Repeat the fixed returning coarse schedule $2N+1$ times, using
coordinate majorities. Fewer than $N$ substitutions overall guarantee
the correct coarse record. Route the whole class into a fixed patch
about zero of radius at most $\delta_0$ and start the estimate at zero.
Keep all candidates in this patch, including after corrupted votes.
For the majority grids, feasibility means that the candidate is within
the current radius of the estimate and reproduces the voted comparisons
under the actual disk rules. On an honest visit with a correct estimate
to that radius, the routed seed itself witnesses feasibility.

At depth $j$
use $\delta_j=2^{-j}\delta_0$ and weight $w_j=\lceil2^{3j/4}\rceil$.
For each comparison take a multiple of five between $2w_j+1$ and
$2w_j+5$ identical probe letters and vote by majority. The position
returns and every true bit agrees. Each visit costs $O(w_j)$.
Push a feasible estimate or record it and hold at final depth $m$.
If infeasible pop, staying at the root. Stop at total visit weight
$Kw_m$ with overshoot at most $w_m$, where $w_m$ is comparable to $N$.

With $E'$ corruptions the weight of visits with a wrong majority
is at most $E'$. Call a node good if $|x-u|\le\delta_j$.
A pop from a good node requires a wrong majority. A pop from a bad
node consumes a distinct push with a wrong majority by the two-grid
guarantee, and $w_{j+1}\le2w_j$. Total pop weight is therefore at
most $3E'$. Pushes cancel against pops of at least their weight or
remain on a stack of weight at most $Cw_m$ by geometric summation.
Root failures also require errors. This leaves weight at least
$(K-C)w_m-7E'$ in terminal outputs, of which at most $E'$ can be
inaccurate by more than $\delta_m/2$. Choose $K>C$ large and then a
sufficiently small fixed substitution fraction in the full $O(N)$
budget so that $E'<N$ and $9E'<(K-C)w_m$. All terminal outputs have
equal weight. Both coordinate medians lie within $\delta_m/2$ of
their true values. Pull back that estimate by the remembered isometry
and reverse the actual route. This proves $O(N^{-4/3})$ error even with
those substitutions. Pad with ignored returning cycles of lengths two
and five if needed, allowing at least four spare letters.
This controller assumes reliable stored estimates and commands.

**Next Lean steps.** Prove the local two-crossing estimate and the
Fibonacci interval count, then feed the resulting local word into
`lift_scan`. Separate the parity gap sum from the disk implementation.
For adaptation first prove the anisotropic lattice covering lemma and
the uniform comparison bound on the entire patch. The weighted stack
argument then needs only the two honest-grid guarantees.
