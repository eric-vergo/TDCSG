# A centered disk copy at order seven

Authors: Eric Vergo and OpenAI GPT-6.3 Astra

[Lean](../../TDCSG/Physics/Seven.lean) proves
$$
r_c(7)\le 1.623576155885 < 1.623576492.
$$
At the smaller radius there is an algebraic chord, an algebraic slice
walk and a dense coset walk. One physical orbit has a closure containing
an open ball on which every point has infinite orbit. Sharpness of the
bound and algebraicity of $r_c(7)$ remain open.

## Why the shift helps

Use the [same packed words](../order-seven/seven-close-pair.md#how-the-kernel-checks-the-words)
of lengths $58{,}470$ and $59{,}472$. Write $\zeta=\exp(2\pi i/7)$,
and denote the folded points after $m$ switches by $p_m,q_m$ with
$p_0=\zeta^6/2$ and $q_0=\zeta/2$. Write $P,Q$ for the final points.
The center of the relative rotation is
$$
c=\frac{P-Q}{\zeta-\zeta^6}.
$$
The unshifted test pays the full $|c|$ in extra radius at every prefix.
A switch sends $z$ to $\zeta^k-z$, so the actual offset reverses sign.
For a trial shift $b$ the points to check are exactly
$$
p_m+(-1)^m\zeta^6 b,\qquad q_m+(-1)^m\zeta b.
$$
If they fit at folded radius $s$, then every offset $x$ with
$|x-b|\le r/2-s$ works at physical radius $r$. In particular the entire
disk $|x-c|\le R|c|$ fits once
$$
R|c|+|c-b|\le r/2-s.
$$
[The shifted copy theorem](../../TDCSG/CriticalRadius/FoldedChordCopy.lean)
uses this inclusion to implement the right turn on the model disk. Its
scale is $2c$, algebraic and nonzero because the original endpoints are
algebraic and distinct.

## Checking the certificate

The [grid checker](../../TDCSG/CriticalRadius/SevenClosePair.lean)
uses $S=2^{62}$ and $b=0.000000424624793969362\,i$. To reproduce the
integer check, decode each packed word in chronological order. Subtract
$2S$ from each stored coordinate of the initial half-root and of each
root. At every step replace the integer point by the root minus the
point. Including the start and end, add the following vector to each
unshifted point **for the distance test only**.

| Word | Vector at step $m$ |
|---|---|
| First | $(-1)^m(1531010731148,1220940316184)$ |
| Second | $(-1)^m(-1531010731148,1220940316184)$ |

For each resulting pair $(u,v)$, Lean checks
$$
10^{30}(u^2+v^2)\le (811787388530814 S)^2.
$$
An independent integer replay finds the largest squared distances at
steps $19{,}402$ and $19{,}403$, respectively. The shifted grid points
there are $(87704029608976085,3742681085493718853)$ and
$(87704029608976086,-3742681085493718853)$. These indices help
reproduce the computation. The proof checks all prefixes directly.

The real cyclotomic cubic isolates $2\cos(2\pi/7)$ between
$1.24697960371746706105$ and $1.24697960371746706106$. The root and
shifted seed errors are at most $\varepsilon=2.5\cdot10^{-18}$ each.
After $m$ switches the error is at most $(m+1)\varepsilon$. Thus
$s=0.811787388531$ covers every exact shifted point.

Both lengths are even. The shifted grid endpoints differ by one grid
unit in the real coordinate and agree in the imaginary coordinate.
Consequently the exact endpoints satisfy
$$
|(P-Q)-(\zeta-\zeta^6)b|
\le (58471+59473)\varepsilon+10^{-18}
\le 2.95\cdot10^{-13}.
$$
Since $|\zeta-\zeta^6|\ge1.5636$, this gives
$|c-b|\le\delta=1.9\cdot10^{-13}$. The final rational check is
$$
1.623576492\,(|b|+\delta)+\delta
\le 1.623576155885/2-0.811787388531.
$$
This transports the [existing walks](../../TDCSG/CriticalRadius/SevenChordCopy.lean).
To check the proof from the repository root, run
`lake build TDCSG.Physics.Seven`. The packed data and every block proof
are in the grid checker. No search program is needed.

## What would imply algebraicity

If the group **at the critical radius** implements a scaled right turn
from any model radius $R\ge1.623576155885$ on its whole right disk,
then $r_c(7)$ is algebraic. The scale may be any nonzero complex number.
Indeed the dense coset walk persists at $R$ and
[transfers to the critical radius](../../TDCSG/CriticalRadius/DenseCosetCopy.lean),
where the [dense coset criterion](../../TDCSG/CriticalRadius/DenseCosetOrders.lean)
applies. The certificate supplies the turn at the upper bound. Whether
such a turn exists at the critical radius remains unresolved.
