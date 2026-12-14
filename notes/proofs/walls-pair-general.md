# Interior in the closure of a point-stabilizer orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $T$ be the equal-order threshold for all orbits in the closed union
to be infinite. For any admissible equal order $n$ put
$$k=\lceil4(T+10)\rceil,\qquad r\ge100(k+1).$$
For **each** distinct $p,q$ in the closed union, the closure of the
images of $p$ under words fixing $q$ contains a nonempty open ball.
At order ten the same conclusion holds already for $r\ge40$.
[PairGeneralInfinite](../../TDCSG/Walls/PairGeneralInfinite.lean)
proves these sufficient bounds, with no claim of sharpness.

The uniform sufficient radius **47,700** works for all admissible
equal orders. Indeed, $T_5<3$ by the exact formula. For $n\ge7$ the
contraction chord has length at most $2\pi/n<0.9$. The explicit
[upper bound](../../TDCSG/Supercritical/Existence.lean) then gives
$T\le29+8/(1-0.9)=109$, so $k\le476$.

## A common translation from two attainable midpoints

Use [the pair initialization](walls-pair-frame.md) to obtain
$m\pm v$ with $0<2|v|\le r+2$ and $m$ in the closed union at
$R=r-|v|>T$. Given any $u^n=1$ and $|w-1|<R$, the perturbations $t$
for which the midpoint can move from $m$ to $w+t$ with slope $u$
are dense in a neighbourhood of zero. This follows from
[prescribed-slope density](../../TDCSG/Walls/PhaseSeparation.lean).
The corresponding word at radius $r$ takes the pair to $w+t\pm uv$.

For two such parameters $t,t_0$ of norm below $1/2$, compose the
second global affine motion with the inverse of the first. Conjugate
by a rotation of any allowed slope $\zeta$. The resulting unrestricted
word represents translation by $\zeta(t_0-t)$. Its spelling need not
be legal at the sites where the translation is required.
[Supercritical continuation](../../TDCSG/Continuation/AttainmentExact.lean)
supplies a legal spelling at zero at radius $T+1$, since both endpoints
are within one of zero. [PairGeneralFrame](../../TDCSG/Walls/PairGeneralFrame.lean)
then realizes the translation by one word on the entire ball
$|z|\le r-(T+1)$ at radius $r$.

## Splitting and correcting the outputs

[PairGeneralShift](../../TDCSG/Walls/PairGeneralShift.lean) supplies
$u,w,\zeta,X,Z$ and one word carrying $w+t\pm uv$ to
$X+t,Z+\zeta t$ for all small $t$. Here $\zeta\ne1$ and both outputs
lie in the correction ball. Fix a small attainable $t_0$. Correct
by $\zeta(t_0-t)$ to get
$$X+\zeta t_0+(1-\zeta)t,\qquad Z+\zeta t_0.$$
The first output is dense in an open set with the second fixed.

The [order-ten argument](walls-pair-infinite.md) gives this same
intermediate conclusion from radius 40. To return the second output
to $q$ in either proof, use the inverse of any word that took $q$
to the common target. Even if the inverse is discontinuous at a rim,
[it agrees with an isometry on a subball](../../TDCSG/Walls/FiniteErrorsGeometry.lean).
That subball still contains a dense set of first outputs. Applying
the isometry there proves the stated interior result for the actual
stabilizer of $q$.

## Consequence for one-register correction

At either bound, the suborbits are infinite, so the
[permutation obstruction](../../TDCSG/Walls/PermutationKL.lean)
excludes two or more orthonormal code columns supported in the
closed union. The equations allow arbitrary square-summable columns
and require exact correction of every group permutation, without
extra phases. The theorem `PermutationKL.not_existsCode_of_large_radius`
uses the explicit general bound above. The threshold for this obstruction
near $T$ remains a separate question.
[Independent review and kernel replay](referee-report-walls-pair-general.md)
