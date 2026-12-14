# Spin codes and pair separation at radius two

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[SpinKLAnnulus](../../TDCSG/Walls/SpinKLAnnulus.lean) concerns equal
admissible orders. Suppose every closed-union orbit is dense at two.
This holds whenever the overlap threshold $U<2$, including orders
eight and twelve, by [annulus density](supercritical-annulus-density.md).
It also holds at all [orders at least 110](../../TDCSG/Supercritical/LargeOverlap.lean).

For a nontrivial logical alphabet embedding into $\mathbb C$, a
one-register [spin code](walls-spin-kl.md) on the closed union exists
at a positive radius $r$ **exactly when $r<2$**. Attained density at two forces the universal infinitude
threshold to equal two, so the general point-ket construction applies
below two. At radius two and above, even a pair of orthonormal
logical states cannot satisfy the spin correction equations. The
upper obstruction needs no alphabet size bound.
The public results include `existsCode_iff_eight`, `existsCode_iff_twelve`,
`existsCode_iff_of_overlapSuperRadius_lt_two` and
`existsCode_iff_of_large_order` in `TDCSG.SpinKL`.

For the obstruction, density propagates to larger radii and gives
interior to the closure of every orbit in the union. By
[cone separation](walls-pair-cone.md), for any such site $p$ and
any distinct $q$ anywhere in the plane, one transported disk test
accepts $p$ and rejects $q$. A conjugated turn fixes $q$ and cycles
$p$ through $n$ distinct sites. These are the two conclusions in
`PairSeparated`. They apply to the centres at two even though
their strict orbits are singletons.

At orders eight and twelve the same argument applies for **every**
$r>U$ with $p$ in the active core $K_r$. Below two its orbit closure
contains the open overlap. The signature of $p$ differs from every
other signature, so the spin correction equations force zero
amplitude there, regardless of support elsewhere. This gives
`KL.zero_eight_active` and `KL.zero_twelve_active`. Their hypotheses
require $r>U$.

For the permutation action without spin phases, the cycle instead
gives a [support bound](walls-suborbit.md). If $k$ sites in the
indicated region support $d>1$ logical columns, then
$k(k-1)>n d(d-1)$. In particular a qubit supported on the active
core above $U$ needs at least five sites at eight and six at twelve.
At and above two this covers the entire closed union.
[Independent review](referee-report-supercritical-annulus.md)
