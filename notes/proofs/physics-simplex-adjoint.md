# Simultaneous selectors with an adjoint test

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Take the matched code $u_j\otimes e_j$ from the
[positive measurement problem](physics-simplex-detector.md). The $m=k+1\ge3$
left vectors are unit vectors with common real overlap $-1/k\le r\le1$.
The right labels are orthonormal. Require $\sum_i F_i=I$ and test both
$F_i$ and its ambient adjoint against the same sector selector.
The error is the **squared operator norm** on all coherent inputs,
including the part leaving the code. For three labels with complex
overlaps of equal magnitude, the [cyclic selector problem](physics-cyclic-selector.md)
tracks the phase of their product and gives the corresponding
positivity criterion.

In `TDCSG.Physics.Holography.SimplexDetector.Adjoint`,
[`optimal` and `optimal_tested`](../../TDCSG/Physics/SimplexAdjointAttain.lean)
give the same least error for symmetric maps and for maps with both tests.
Set $T=\sqrt{k+k(k-1)r}$ and $b=\sqrt{k(1-r)/m}$. Then

$$
 E_* = \frac{1}{m^2}\left(\frac{k^2 r}{T+(k-1)b}\right)^2.
$$

The maps are everywhere-defined complex linear maps on an inner product
space. `Tested` asks for the adjoint pairing on the entire space. The
two tested maps average to a symmetric one, preserving their sum condition
and error bound by convexity. Orthogonality on the right reduces each
coherent test to all columns by `SimplexDetector.bounds_iff`.

## A shifted test vector for each column

[The lower bound](../../TDCSG/Physics/SimplexAdjointLower.lean) works even
for a singular Gram matrix. Write $S=\sum_i u_i$, $d_j=u_j-F_j u_j$.
For arbitrary vectors $s_j$, symmetry and the identity sum give

$$
 mk r=\sum_j\operatorname{Re}\left(
  \langle S-u_j+s_j,d_j\rangle+
  \sum_{i\ne j}\langle u_i-s_j,F_i u_j\rangle\right).
$$

Indeed each shift pairs with $d_j-\sum_{i\ne j}F_i u_j=0$.
The unshifted expression reduces to
$\sum_j\operatorname{Re}\langle S-u_j,u_j\rangle$ after the terms
containing the maps cancel. Now $\|S-u_j\|=T>0$. Choose
$s_j=(T-b)(S-u_j)/(kT)$. The correct test vector has length
$(mT-b)/k$. Each wrong test vector has length $b$, since for
$i\ne j$ we have $\langle u_i,S-u_j\rangle=T^2/k$.
Cauchy–Schwarz with all column norms bounded by $\sqrt E$ gives

$$
 k|r|\le ((mT-b)/k+kb)\sqrt E
 =\frac{m}{k}(T+(k-1)b)\sqrt E .
$$

## Equal errors and the cost of positivity

In the interior let $a=\sqrt{(1+kr)/m}$ and $c=k^2r/(T+(k-1)b)$.
Use the [simplex block construction](../../TDCSG/Physics/SimplexDetectorEffect.lean)
with real entries $t,y$ and $d=b(k-y)/(k-1)$. Solve
$X=ka-tb=ka c/T$ and $Y=(m-y)b-ta=-bc/T$.
The **minus sign** in $Y$ gives $kd-Y=c$. Indeed,

$$
 k^2r=kaX-bY+b(k-1)(kd-Y),\qquad T^2=(ka)^2+b^2 .
$$

The correct squared error scaled by $m^2$ is $A=X^2+Y^2=c^2$.
The wrong one satisfies $k^2 W=A+(k^2-1)(kd-Y)^2$ and also equals
$c^2$. These identities are used in `wrong_split` and `equalize`.

At $r=-1/k$ take $P_i=(k/m)|u_i\rangle\langle u_i|$ and
$F_i=P_i+(I-\sum_j P_j)/m$. Here $\sum_j P_j$ projects onto the input
span. At $r=1$ take $F_i=I/m$. Both witnesses are positive, in any
ambient dimension, and give $1/m^2$ and $k^2/m^2$ respectively.

[`strict_gap` and `equality_iff`](../../TDCSG/Physics/SimplexAdjoint.lean)
show positivity costs accuracy everywhere except those endpoints and zero.
For negative interior overlap,
$T^2-(k-(k-1)b)^2=2k(k-1)b(1-b)>0$. For positive overlap, take
$t$ from the positive optimizer and set $q=2t+a/b$, $z=b(k-t^2)$.
Then $k^2r=(kaq+2kb)z$, $z>0$ and $L=\sqrt{q^2+1}>3$.
Use $kaq+b\le TL$ and $(2k-1)b<(k-1)bL$ to get $c<zL$.
The positive squared error is $(zL/m)^2$.

With only the forward test, `exact_without_adjoint` constructs a resolution
with zero error in the interior using the dual vectors
$(u_i-rS/(1+kr))/(1-r)$.

## A three-label check

[At overlap $17/20$](../../TDCSG/Physics/SimplexAdjointThree.lean)
the squared error is zero with only the forward test. For the other tests,

$$
 \underbrace{289(19-\sqrt{37})/14580}_{\text{adjoint optimum}}
 < \underbrace{41/144}_{\text{symmetric trial}}
 < \underbrace{13/45}_{\text{positive optimum}} .
$$

The same file checks negative overlap, orthogonal inputs and both singular
limits. General complex overlap patterns remain open. For three labels a
next test is varying the phase of the cyclic product of inner products at
fixed magnitudes. In a tensor cut this model applies to one matched product
per sector with orthogonal opposite labels. It does not cover arbitrary
superpositions within each sector.
