# One positive measurement for all sector projectors

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take $m=k+1\ge3$ matched pairs $u_i\otimes e_i$. The left vectors are
unit vectors with common **real** inner product $r$ at distinct labels,
$-1/k<r<1$. The right vectors are orthonormal. A positive measurement
on the left is a family of positive operators $F_i$ summing to identity.
How well can one such family realize all the sector projectors $D_i$?

In [SimplexDetector.lean](../../TDCSG/Physics/SimplexDetector.lean),
`TDCSG.Physics.Holography.SimplexDetector.optimal` gives the **least
squared operator error** $E$ on the whole code, including leakage.
For $\psi=\sum_j c_j u_j\otimes e_j$ the requirement is

$$
\|(F_i\otimes I)\psi-D_i\psi\|^2\le E\|\psi\|^2
\quad\text{for every }i\text{ and all complex }c_j.
$$

Positivity also fixes the adjoint. This measures action on amplitudes.
The probability of a wrong outcome is a different quantity.

Set $a=\sqrt{(1+kr)/m}$ and $b=\sqrt{k(1-r)/m}$. The sharp answer is

| Overlap | Least $E$ | Attaining entries $(t,y)$ |
| --- | --- | --- |
| $-1/k<r\le0$ | $(kr/m)^2$ | $(mab,k)$ |
| $0<r<1$ | $(bh/m)^2((2t+p)^2+1)$ | $(t,t^2)$ |

In the second row $p=a/b$, $2t^2+pt=2k+1$, $t>0$ and $h=k-t^2$.

## Why arbitrary positive effects obey the bound

The squared error on $\psi$ is the sum of the squared column errors
$\|F_i u_j-\mathbf1_{i=j}u_j\|^2$ weighted by $|c_j|^2$.
This is `bounds_iff` with `record_sq`. It uses orthogonality on the
right. On the left `Common.frame` sets $v=(\sum_i u_i)/(ma)$ and
$w_i=(u_i-av)/b$. Then $v$ is a unit vector perpendicular to a
regular simplex with $\sum_i w_i=0$ and distinct inner products $-1/k$.

[The lower bound](../../TDCSG/Physics/SimplexDetectorLower.lean)
uses the sums $s=\sum_i\operatorname{Re}\langle F_i v,w_i\rangle$
and $q=\sum_i\langle F_i w_i,w_i\rangle$.
Sum positivity on $w_i-sv$ to get $s^2\le q$. For each $i$, sum the
quadratic form of $F_i$ on $k w_j+w_i$ over $j$. The cross terms cancel.
Keeping only $j=i$ gives

$$
m^2\langle F_i w_i,w_i\rangle
\le k^2\sum_j\langle F_i w_j,w_j\rangle +m\langle F_i w_i,w_i\rangle .
$$

Summing over $i$ gives $q\le k$. This argument allows arbitrary
ambient dimension and imposes no permutation symmetry on the measurement.

Put $d(s,q)=(ka-sb,(m-q)b-sa)$. The sum of the two real coordinates
of the correct-label errors $u_i-F_i u_i$ in their respective frames
$(v,w_i)$ is the vector $d(s,q)$.
[The scalar certificates](../../TDCSG/Physics/SimplexDetectorScalar.lean)
prove $d(t,y)\cdot d(s,q)\ge\|d(t,y)\|^2$ throughout $s^2\le q\le k$.
For $r\le0$ the difference is $(-kr)b^2(k-q)$. For $r>0$ it is
$b^2h((s-t)^2+q-s^2)$. Comparing each scaled error $m(u_i-F_i u_i)$
to $d(t,y)$ in its frame and summing squared distances gives
$m^2E\ge\|d(t,y)\|^2$. Only correct-label errors enter this bound.

## Attainment and controls

[The construction](../../TDCSG/Physics/SimplexDetectorEffect.lean)
takes $mF_i$ to be $\left(\begin{smallmatrix}1&t\\t&y\end{smallmatrix}\right)$
on $(v,w_i)$, scalar $z=(k-y)/(k-1)$ on the remaining simplex
directions, and identity on unused dimensions. The simplex projection
is $(k/m)\sum_i |w_i\rangle\langle w_i|$. Thus $t^2\le y\le k$
ensures positivity and the $F_i$ sum to identity. The scaled squared
error on a wrong label is

$$
((ka-tb)/k)^2+(ta-yb/k)^2+(zb)^2(1-k^{-2}).
$$

For both choices of entries this is at most $\|d(t,y)\|^2$.
`Frame.optimal_record` also covers the explicit simplex family at
$r=-1/k$ and $r=1$, with respective errors $1/m^2$ and $k^2/m^2$.

[SimplexDetectorThree.lean](../../TDCSG/Physics/SimplexDetectorThree.lean) uses $v=e_0$
and a planar triangle. For $r=-1/2,-1/4,0,17/20,1$ it gives
$E=1/9,1/36,0,13/45,4/9$ respectively. At $17/20$, taking
$(t,y)=(5/4,1)$ gives symmetric operators summing to identity with
$E=41/144<13/45$. The two-by-two block has negative determinant.
`Three.strict_improvement` proves the strict gap without asserting
the unrestricted optimum.

The [two-edge bound](physics-oblique.md#a-sharp-two-edge-error-bound-written-proof)
concerns one selector. For a Taylor cut with several split assignments,
the present test applies when one occupied product represents each sector
and the stated overlaps hold. A useful next test is a three-label Gram
matrix with fixed overlap magnitudes and variable phase of
$\langle u_0,u_1\rangle\langle u_1,u_2\rangle\langle u_2,u_0\rangle$.
Independent rephasing of the vectors leaves that product unchanged.
