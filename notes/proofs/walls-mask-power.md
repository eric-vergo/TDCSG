# How stable is a finite translation mask?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A mask of $m$ distinct points acts on the discrete plane by
$Bc(z)=\sum_{a\in A}w_a c(z-a)$. Suppose $c$ is summable,
$\sum_z |c(z)|\le M$ and $|Bc(z)|\le\varepsilon$ everywhere.
For any $b\in A$, [MaskPower.bound](../../TDCSG/Walls/MaskPowerBound.lean) gives
$$
 |w_b|\,|c(x)|^r \le K_m\varepsilon M^{r-1},
 \qquad r=2^{m-1},\qquad K_m=2^{\max(m-2,0)}4^{\max(r-2,0)}.
$$
Weights may be complex. One can choose any largest tap, and there is
no separation or input support parameter. With even one nonzero weight,
zero residual forces $c=0$ by `cancel`.

| Taps | Lower bound on optimal natural exponent | Proved exponent | Proved constant |
| --- | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 1 |
| 3 | 3 | 4 | 32 |
| 4 | 4 | 8 | 16384 |

## Two taps, including a finite crop

On a line put $e_k=u f_k+v f_{k-1}$. The identity
$$
 e_{-j} f_j-e_{j+1} f_{-j-1}
 =u(f_j f_{-j}-f_{j+1}f_{-j-1})
$$
uses each residual from $-N<k\le N$ once for $0\le j<N$.
[The telescope](../../TDCSG/Walls/MaskPowerPair.lean) gives the sharp
constant one on the whole line by summability. With only those $2N$
tests, let $M_N$ be the mass on $[-N,N]$ and $t=|f_0|$. Choose the
opposite pair with smallest combined mass. For $N>0$, `pair_crop` yields
$$
 |u|t^2\le\varepsilon M_N+|u|\left(\frac{M_N-t}{2N}\right)^2.
$$
With zero residual and $u\ne0$, this forces $(2N+1)t\le M_N$.
A constant line with $u=-v=1$ attains equality in every crop.
[The controls](../../scripts/walls/MaskPower.lean) also check both signs
of the smaller tap, equality on a single atom and failure without
summability. [Alternating tents](walls-mask-spectrum.md) attain equality
for equal weights at arbitrarily small normalized residual.

## Removing a tap by modulation

Translate the target to zero. For $\chi(z)=\exp(i p(z))$ with additive
real $p$, convolve $c$ with $\chi c$. The resulting $g$ has mass at
most $M^2$. In [step](../../TDCSG/Walls/MaskPowerReduction.lean), subtracting
the two modulated residual equations gives a mask with weights
$w_j(\chi(j)-\chi(a))$ and error at most $2M\varepsilon$ on $g$.
It loses tap $a\ne b$. At zero, $g(0)$ is the character sum $H(p)$
of $h(z)=c(-z)c(z)$. The reduced estimate with exponent $r\ge2$
bounds $|w_b|\,|1-\chi(a-b)|\,|H(p)|^r$.

[weighted_atom](../../TDCSG/Walls/MaskPowerWave.lean) removes the
vanishing factor without integration. Suppose $D=|1-\chi(d)|$,
$d\ne0$ and $D|H|^r\le L^r$ for $L\ge0$. Then
$\sqrt D|H|\le A\sqrt D+B$ with $A=L/2$ and $B=L$.
Average $H(p)$ and $H(p+q)$ where $\exp(i q(d))=-1$.
The new gap at $2d$ is the product of the old gaps. Their square
roots $u,v\le3/2$ satisfy $u+v\le3/2+2uv/3$. The new majorant has
coefficients $A+B/3,3B/4$, so $2A+3B$ cannot increase.

At each stage multiplication by the new gap's complex factor bounds a
difference of coefficients by $2A+3B\le4L$. Here `atom_le` isolates
the zero coefficient by finite half-sums of characters and dominated
convergence. The successive modulations preserve $h(0)$ and only
decrease other magnitudes. The companion at $-2^k d$ tends to zero by
summability. Hence $|h(0)|\le4L$. Since $h(0)=c(0)^2$, the exponent
doubles and the constant changes from $K$ to $2K4^r$.

## Why smaller exponents fail

Take the $n$th backward difference, with $m=n+1$ nonzero binomial taps.
Start with the indicator of the integers in $[-nN,0]$ and apply $n$
moving sums of length $N$. The central value is $N^n$, the support lies
in $[-nN,nN]$ and the mass is at most $(2n+1)N^{n+1}$. Each difference
collapses one moving sum to its endpoints, so the residual is at most
$2^n$. Divide by the mass bound. For every natural $p\le n$ and every
$K>0$, [lower](../../TDCSG/Walls/MaskPowerLower.lean) constructs a finite
input with $|c(0)|^p>K\varepsilon$. The same fixed mask works after
normalizing its largest weight to one by `normalized_lower` in the controls.

For general $m\ge3$ these proofs leave a gap between $m$ and $2^{m-1}$.
One possible approach uses the [Turán–Nazarov inequality](https://www.mathnet.ru/eng/aa397)
in the form of [Bownik and Speegle, Theorem 2.1](https://arxiv.org/pdf/1206.1657#page=3).
For a trigonometric sum $f$ with $m$ distinct real frequencies,
apply it on $I=[-L,L]$ with $E=\{x\in I:|f(x)|<u\}$. It gives
$|E|/|I|\le A(u/\sup_I|f|)^{1/(m-1)}$ with an absolute constant
$A$. As $L$ increases, averaging against any one frequency shows
that the limiting supremum dominates the modulus of its coefficient.
Compare the estimate in [Lawton, equation (3)](https://arxiv.org/pdf/1904.09373#page=1).
Transferring this distribution estimate to a sharp bound for the
mask requires a further inverse estimate. The Lean proofs above use
neither external result.

## Fivefold observations

[The chart estimates](../../TDCSG/Walls/MaskPower.lean) apply the
[boundary jump](walls-arc-tomography.md) with error $2\varepsilon$.
A disk test family $U$ at the chosen radius supplies an upper bound
on mask size by zero padding. `slice_bound` controls totals at repeated
radius-offset pairs against a continuous background on a dense set.
`chart_bound` controls individual coefficients of distinct translated
charts from uniform occupation readings. All radii must be supercritical.
At or above the necklace radius, `necklace_chart` gives
$|c_i|^2\le2M\varepsilon$ even when other rows approach criticality.

A sharper geometric test remains open here. At radius $s$ in the
two-disk regime, displacements $|v|=s$ with $\operatorname{Re}v>1$
put $1+v$ on the exposed right arc and $-1+v$ inside the right disk.
This suggests a singleton jump and a direct $2\varepsilon$ bound.
[exists_mask_limit](../../TDCSG/Walls/ArcTomographyJump.lean) selects
an unspecified mask. To use the exposed arc, extend the jump argument
to a prescribed uncountable family of displacements, retaining its
crossing avoidance, dense sampling and summable limit.

Replay with `lake build TDCSG` and `lake env lean scripts/walls/MaskPower.lean`.
