# A sharp spin threshold for one site register

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $D_r$ be the union of the two closed radius-$r$ disks with centres
$-1,1$. Both generators have order $n$. Write $T_n$ for the first
radius where all orbits in the union are infinite.

**Theorem.** For admissible equal orders ($n=5$ or $n\ge7$), allow all
spin lifts on the first moving-frame line. At $0<r<T_n$, there are
orthonormal columns satisfying the exact Knill–Laflamme equations for
any alphabet that embeds into $\mathbb C$. At $r>T_n$ even two columns
are impossible. The obstruction includes $r=T_n$ for $n=5,7,10$
and whenever closed-union density is attained at two.

| Order | Exact range with a nontrivial code | Lean theorem |
| --- | --- | --- |
| Five | $0<r<2\sqrt{4-\sqrt5}$ | [existsCode_iff_five](../../TDCSG/Walls/SpinKL.lean) |
| Seven | $0<r<\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$ | [existsCode_iff_seven](../../TDCSG/Walls/SpinKL.lean) |
| Eight | $0<r<2$ | [existsCode_iff_eight](../../TDCSG/Walls/SpinKLAnnulus.lean) |
| Ten | $0<r<2$ | [existsCode_iff_ten](../../TDCSG/Walls/SpinKL.lean) |
| Twelve | $0<r<2$ | [existsCode_iff_twelve](../../TDCSG/Walls/SpinKLAnnulus.lean) |
| Admissible with $U_n<2$ | $0<r<2$ | [existsCode_iff_of_overlapSuperRadius_lt_two](../../TDCSG/Walls/SpinKLAnnulus.lean) |
| $n\ge110$ | $0<r<2$ | [existsCode_iff_of_large_order](../../TDCSG/Walls/SpinKLAnnulus.lean) |

The [general statements](../../TDCSG/Walls/SpinKL.lean) are
**existsCode_of_lt_superRadius**, **not_existsCode_of_superRadius_lt**
and **existsCode_iff_of_ne** in the namespace **TDCSG.SpinKL**.
See the [radius theorems](../supercritical-radii.md) for the endpoint values.

## What the error equations test

Each site has one complex amplitude. A logical basis column is an
arbitrary vector in $\ell^2(\mathbb C)$ for counting measure, vanishing
off $D_r$. Even an uncountable alphabet is allowed. Each column still
has at most countable support. A fixed code must work for every
unknown lifted word, including inverses, with no length bound and no
erasure. There is no auxiliary input register or word flag.

For a lift $G$ with planar permutation $g$, let $s_G(x)$ be the first
moving-frame phase. The unitary on the site register is
$$
U_G|x\rangle=s_G(x)|gx\rangle .
$$
The [lift formulas](../../TDCSG/Family/SpinKernel.lean) give
$s_G(x)^{2n}=1$ and $s_{GH}(x)=s_G(hx)s_H(x)$. Reindexing the sum of
squared norms proves isometry, and $U_{G^{-1}}$ gives the inverse.
The union is invariant. No fixed-frame unitarity of a shear is needed.
[The Lean construction](../../TDCSG/Walls/SpinKLBasic.lean) proves
that the relative error is $U_{G^{-1}H}$ and that the equations are
equivalent to orthonormality and
$$
\forall G,H\ \exists z_{G,H}\ \forall i,j,\qquad
\langle U_G C_i,U_H C_j\rangle=z_{G,H}\langle C_i,C_j\rangle .
$$
These equations cover every logical matrix entry, including the
off-diagonal ones. The result concerns exact scalar compression.
It does not construct a recovery channel with an external reference
or treat a second polarization, finite resolution or approximate recovery.
For phase-free permutation errors at order ten, arbitrary
square-summable codes are excluded from radius forty. The range
$2\le r<40$ remains open in that model.
[Permutation equations](walls-permutation-kl.md)

## A lower bound with continuum many labels

Below $T_n$, [the site theorem](walls-spin-sites.md) gives an open
ball with a common syndrome and a common signature. The signature
lists every transported closed-disk test that answers yes. Finitely
many tests at a chosen label determine the phase of any fixed lift
there. Thus the lift phase is constant across the ball. The common
syndrome says $g(x)=h(y)$ exactly when $x=y$ and $g(a)=h(a)$ at a
reference label $a$. Consequently each pair of corrupted kets has
inner product zero for distinct inputs, and for equal inputs the
common value is
$\overline{s_G(a)}s_H(a)\mathbf 1_{g(a)=h(a)}$.
A homeomorphism from $\mathbb C$ onto the ball supplies enough sites
for the full alphabet.

## Separating a site even with infinite supports

For every transported test $t$, a
[full spin turn](../../TDCSG/Physics/HolographyDisk.lean) gives a lift
fixing the plane with sign $\chi_t(x)$ equal to $-1$ for yes and $1$
for no. Fix three logical indices $i,j,k$ and set
$$
F(x)=\overline{C_i(x)}C_j(x)-\langle C_i,C_j\rangle |C_k(x)|^2 .
$$
This is summable by Cauchy–Schwarz. For every lift $G$ fixing the
plane, scalar compression gives $\sum_x s_G(x) F(x)=0$. The same
vanishing holds after multiplying $F$ by
$(1+\chi_t(p)\chi_t(x))/2$, by combining the equations for $G$ and
its product with the test lift. Iterating keeps just the sites whose
answers match those of $p$ on the chosen finite bank.

Order the finite banks by inclusion. For each $x$ with a different
signature, one test eventually removes it. The retained summands are
bounded by $|F(x)|$, so dominated convergence gives $\sum_{x\sim p} F(x)=0$,
where $x\sim p$ means equality of full signatures. Equivalently the
projection onto each signature class has scalar compression with scalar
$\sum_{x\sim p}|C_k(x)|^2$.
[Signature projection and zero amplitudes](../../TDCSG/Walls/SpinKLSign.lean)

If $p$ is the only permitted site of its signature, two distinct
columns have zero cross product there and equal squared modulus.
Both amplitudes vanish. Where every site is distinguished this
contradicts normalization. The same argument rules out mass on
specific sites even in a code using other sites. At the first
critical radius every infinite-orbit site has this property. At
order ten every active site already has it for
$r\ge U_{10}=\sqrt{34-14\sqrt5}$, including the range below two where
codes elsewhere still exist. At eight and twelve every active site
has zero amplitude for $r>U_n$, regardless of support elsewhere.
[Annulus consequences](walls-spin-kl-annulus.md)
