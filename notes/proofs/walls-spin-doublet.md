# Exact recovery of both moving-frame polarizations

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At order ten, let $r\ge U_{10}$ and let $K_r$ be the closed active core,
the union of the rotated closed lenses. Remove the
[six exceptional orbits](walls-golden-isotropy.md) of return orders
$10,2,2,2,5,5$ to form $R_r$.

**Lean result.** Within $K_r$, the sites that can carry nonzero amplitude
in some exactly correctable qubit code are precisely $R_r$. Every such site
works by itself. An occupied active site limits the logical dimension
to two even when the rest of the support is unrestricted. One common
choice of site frames corrects the doublet on all of $R_r$. Every such
phase convention is nowhere continuous, even on a single regular orbit.

Here the errors are all lifted words on one counting-measure register,
with exact site labels, no word flag and no erasure. The code criterion
is exact Knill–Laflamme scalar compression. The
[one-line obstruction](walls-spin-kl.md) concerns a single polarization.
The closed tests here include the rim and the threshold itself. For
$r\ge2$ the core is the full closed union.

## The decoder

[SpinDoublet](../../TDCSG/Walls/SpinDoublet.lean) works at any nonzero
equal order and positive radius. In the [moving metric](physics-spin.md)
a lift $G$ over a permutation $g$ sends a spinor at $x$ to $gx$ by
$D(s)=\operatorname{diag}(s,\bar s)$, where $s=s_G(x)$ is the unit
phase of [SpinKernel](../../TDCSG/Family/SpinKernel.lean). Its square
is the affine slope. This includes inverse turns and inactive letters.

A gauge on a union of orbits assigns $|u(x)|=1$ with
$u(gx)=s^2u(x)$. By `exists_gauge_iff` it exists exactly when every
return slope is one. Choose a base in each orbit and use the slope
from that base. Two choices of path agree since their quotient is
a return. Conversely, any invertible linear changes of site frames
that make all transports scalar must make each loop scalar by
conjugation, forcing $s=\bar s$ and $s^2=1$ (`no_collision_of_scalar`).

Write $B(x)=\operatorname{diag}(1,u(x))$. Then
$B(gx)D(s)=sB(x)$ by `intertwine`. Starting at a known $p$ with
arbitrary spinor $v$, at the observed $y=gp$ multiply the lower component
by $u(y)\overline{u(p)}$. This is the unique slope from $p$ to $y$.
The result is $sv$ by `decode`.

The subsystem interpretation follows by linearity. Encode a position
wavefunction $a$ and qubit $v$ with amplitudes $a(x)B(x)^{-1}v$.
After the error and $B$ the amplitude at $gx$ is $s_G(x)a(x)v$.
Only the position factor changes. The norm of this factor is preserved
by the weighted permutation, so discarding it preserves the qubit.
The Lean statements prove the fibre identities. This interpretation
does not require a physical implementation of an exact position readout.

## Why arbitrary superpositions cannot use an exceptional site

[SpinDoubletKL](../../TDCSG/Walls/SpinDoubletKL.lean) takes orthonormal
columns $C_i\in\ell^2(\mathbb C;\mathbb C^2)$. For every relative
error $G$ the matrix with entries
$$
\sum_x \langle C_i(gx),D(s_G(x)) C_j(x)\rangle
$$
must be scalar. These sums are over source sites. Cauchy–Schwarz gives
absolute summability. Relative errors run over the same lift group.

Prepending a [sign probe](walls-spin-sites.md) multiplies both components
at the source by the same sign. Subtract the $k,k$ summand times
$\delta_{ij}$ from the $i,j$ summand. The sum remains zero when restricted
to sites matching $p$ on finitely many probes, by successively averaging
the equations with and without a probe, weighted by its sign at $p$.
If $p$ has unique signature, dominated convergence over finite probe sets
leaves only $p$ (`KL.local_entry`). In particular for a loop, writing
$C_p$ for the matrix of columns evaluated at $p$, we get
$$
C_p^* C_p=\alpha I,\qquad C_p^* D(s_G(p)) C_p=\beta_G I.
$$
The identity lift gives the first equation. At an occupied site
$\alpha>0$, so the evaluated columns are independent (`KL.card_le_two`).
With two columns they span the fibre, hence $D(s_G(p))=(\beta_G/\alpha)I$
and the site is collision-free (`KL.no_collision`). Conversely,
`kl_point` verifies the two coordinate kets at any collision-free site.
At ten every active site has unique signature throughout the plane.
The combined statement is `exists_qubit_iff`.

## Density and regularity

[SpinDoubletTen](../../TDCSG/Walls/SpinDoubletTen.lean) proves
`exists_gauge_ten_iff` and `closure_regular`. Each excluded orbit is
countable and dense. The core is the closure of its interior. For
each fixed slope $a=\eta^i$ the [frame criterion](../../TDCSG/Supercritical/GoldenFrame.lean)
gives the endpoints from $p$ as
$$
K_r\cap (ap-a+1+L),\qquad L=\langle 2\eta^j:j\ge0\rangle_{\mathbb Z}.
$$
The coset is dense in the plane, so these endpoints are dense throughout
the core (`dense_slope`). Taking $a=-1$ gives endpoints arbitrarily
near $p$ with gauge value $-u(p)$, proving `not_continuousWithinAt`.

The orbit label in [Taylor records](tensor-taylor.md) is one exactly on
$R_r$ within the core (`regular_iff_order`). The interpretation as the
order of **strict** return slopes requires membership in an earlier
core at some $U_{10}\le t<r$. No strict density assertion at $U_{10}$
is needed.

## Area and pixel resolution

[Spin resolution](walls-spin-resolution.md) formalizes and strengthens
the two arguments below. Every positive-area completed-measurable patch
of the core contains a full cycle of ten lifted slopes. A gauge is
never almost-everywhere measurable on such a patch of its domain.
Every color of a root-valued gauge has full relative outer measure.
The pixel theorem receives a classical label and the observed spin
projector. It gives the sharp bound for each fixed active seed when a
pixel contains a relatively open core patch, and for almost every
active seed with a countable measurable label map. See the
[independent checks](referee-report-fold-resolution.md).

The following alternate arguments use an antipodal pair.

* **Measurability.** Any gauge on a single orbit is Borel there by
  countability. On any measurable positive-area subset of $R_r$ the
  restriction of a global gauge cannot be Lebesgue measurable. Otherwise
  one quarter-circle of values has a preimage $A$ of positive area,
  using half-open quarters so that no two values are antipodal. Some
  square $Q$ satisfies $|A\cap Q|>3|Q|/4$. Indeed cover $A$ by a bounded
  open set of area less than $4|A|/3$ and decompose it up to grid lines
  into maximal dyadic squares contained in it. Choose $t\in 2+L$ so
  close to twice the centre that $|Q\cup(t-Q)|<3|Q|/2$. Then $A\cap Q$
  meets $t-(A\cap Q)$. The resulting $x,y\in A$ satisfy $x+y=t$,
  which realizes slope $-1$ by the frame criterion, a contradiction.
* **Finite resolution.** Suppose the only side information is a classical
  pixel label, and a pixel contains a relatively open patch of the core.
  From a fixed regular seed there are outputs inside that pixel with
  slopes $1$ and $-1$. The respective inputs $(1,1)/\sqrt2$ and
  $(1,-1)/\sqrt2$ give identical output rays and the same pixel.
  For any decoder returning a density matrix the two fidelities, defined as
  overlaps with the input projectors, sum to one. Thus the best
  worst-case fidelity for pure qubits is exactly $1/2$, attained by
  returning the maximally mixed state. This assumes unbounded words
  and no residual position coherence or finer record. With a word
  budget, the next test is the first length at which a pixel contains
  both slopes. Compare this with the [fivefold cost bounds](walls-golden-cost.md).
