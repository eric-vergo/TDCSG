# Optimal erasure decoding for finite occupation strings

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At a known loss location, coherently grouping surviving occupation rows
gives an optimal decoder whose half diamond error depends only on the
lost-word histograms. The largest fiber of the lost-word map separately
bounds the dimension of any encoding into the source. A three-site
example has zero error at either known location and optimal error one
half when only the ordered survivors are supplied.

## From strings to the channel

Let $S$ be the hardware sites and $w_x\in\{0,1\}^S$ the word at source
row $x\in X$. For erased set $U$, write $E(x)=w_x|_U$ and
$R(x)=w_x|_{S\setminus U}$. Splitting the sites permutes computational
basis vectors, sending $|w_x\rangle$ to $|E(x)\rangle|R(x)\rangle$.
Assume $R$ injective on the source. The occupied retained basis is then
isometric to $\mathbb C^X$ by $|R(x)\rangle\mapsto|x\rangle$. This
is a coherent lookup on the surviving state. The hardware carries
no center address or logical letter label.

Let $P_e=\sum_{x:E(x)=e}|x\rangle\langle x|$. The physical partial
trace in occupied coordinates is $\rho\mapsto\sum_e P_e\rho P_e$.
The matrix unit $|x\rangle\langle y|$ survives precisely when
$E(x)=E(y)$. This follows by splitting the full words and tracing
over the lost computational basis. Linearity on matrix units gives
the same identity with any untouched reference. If retained labels
collide, their amplitudes must be added in the same output coordinate
and the grouped decoder need not apply.

## Grouped decoding

Assign a letter $\ell(x)$ and amplitude $a_x$ to each row, with
$\sum_{\ell(x)=i}|a_x|^2=1$ for every $i$. The encoding sends $|i\rangle$
to $\sum_{\ell(x)=i}a_x|w_x\rangle$. Let
$$
 b_{ie}=\sum_{x:\ell(x)=i,\ E(x)=e}a_x|R(x)\rangle,\qquad
 P_i(e)=\|b_{ie}\|^2 .
$$
The nonzero normalized $b_{ie}$ are orthonormal by disjoint support.
Send each to $|i\rangle|e\rangle_D$. Extend isometrically on the
orthogonal complement with fresh ancilla directions, then trace out
$D$. This is a trace-preserving decoder. The phases in $a_x$ enter the
grouped vectors, and zero-weight slices need no image. Measuring the
row before grouping would in general destroy logical coherence.

The resulting logical multiplier is the Gram matrix
$$
 H_{ij}=\sum_e\sqrt{P_i(e)P_j(e)},\qquad H_{ii}=1 .
$$
This follows by tracing out both the lost register and $D$ after
grouping. For the reference input $\psi_p=\sum_i\sqrt{p_i}|i,i\rangle$
with probability vector $p$, squared fidelity is
$F(p)=p^tHp=\sum_e(\sum_i p_i\sqrt{P_i(e)})^2$.
For any decoder, stack its Kraus maps into an isometry. Project its
image of $b_{ie}$ onto logical letter $i$, leaving a vector $v_{ie}$
of norm at most $\sqrt{P_i(e)}$. The ideal projector onto $\psi_p$
has success probability $\sum_e\|\sum_i p_i v_{ie}\|^2\le F(p)$
by the triangle inequality. The grouped decoder attains all these
bounds simultaneously. For an arbitrary pure reference input
$\sum_i\sqrt{p_i}|i\rangle|f_i\rangle$ with unit $f_i$ on positive
weights, the product vectors are orthonormal because of the letter
factor. The grouped decoder has the same fidelity formula in this basis.

Writing $u_i=(\sqrt{P_i(e)})_e$ makes $F(p)$ the squared norm of a
barycenter of the $u_i$. The theorem `histogram_center` specializes
the existing [record radius](physics-record-radius.md) to these
vectors. Compare the environment optimization of
[Bény and Oreshkov](https://arxiv.org/abs/0907.5391).

## Half diamond error

The ideal projector on $\psi_p$ gives every decoder error at least
$1-F(p)$. For the grouped decoder the difference between the ideal
and actual outputs on a pure reference input has matrix
$$
 D_p=\operatorname{diag}(\sqrt p)(\boldsymbol{1}\boldsymbol{1}^t-H)
      \operatorname{diag}(\sqrt p)
$$
on the orthonormal product vectors above. It is traceless with at
most one positive eigenvalue because it is rank one minus positive
semidefinite. Its half trace norm is its largest eigenvalue. For a
unit Rayleigh vector $z$ the form is at most
$q^t(\boldsymbol{1}\boldsymbol{1}^t-H)q$ with $q_i=\sqrt{p_i}|z_i|$.
Cauchy–Schwarz gives $\sum_iq_i\le1$. Every entry in the middle
matrix is nonnegative, so normalizing a nonzero $q$ to a probability
vector can only increase the form. Taking $p=q$ at a maximizer
and $z_i=\sqrt{q_i}$ attains the bound.

Pure inputs with arbitrary reference suffice for the channel
difference. An arbitrary test operator $T$ can first be embedded
in a Hermitian block matrix with off-diagonal blocks $T/2$ and
$T^*/2$. This preserves the trace norms of the test and its image
under the channel difference. A decomposition into positive and
negative parts bounds its image by the maximal image norm of a
state. Decomposing states into pure states gives the claim.
Compare [Watrous, Chapter 3](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf).

The optimal half diamond error is $1-\min_p p^tHp$. It is at most
$\max_{i,j}\operatorname{TV}(P_i,P_j)$ by
$\sqrt{P_i(e)P_j(e)}\ge\min(P_i(e),P_j(e))$. A shared pointwise
subhistogram of mass $1-\eta$ also gives error at most $\eta$.
Exact recovery is equivalent to agreement of all the histograms.
With two letters the optimum is $(1-H_{01})/2$. With $k$ disjoint
histograms it is $1-1/k$.

## Dimension and singleton fibers

Take arbitrary encoder Kraus maps $A_a:\mathbb C^k\to\mathbb C^X$
and decoder Kraus maps $D_d$. The combined branch
$T_{ead}=D_dP_eA_a$ has rank at most $\min(k,b_e)$ where
$b_e=|\{x:E(x)=e\}|$. The probabilities of the branches on
the maximally mixed input are $w_{ead}=\|T_{ead}\|_F^2/k$, which
sum to one by trace preservation. Their contributions to the
maximally entangled projector are $|\operatorname{tr}T_{ead}|^2/k^2$.

For any branch, factor $T=BC$ with columns of $B$ an orthonormal
basis of the range. Then $\|B\|_F^2=\operatorname{rank}(T)$ and
$\|C\|_F^2=\|T\|_F^2$. Cauchy–Schwarz on the sum of products
$B_{it}C_{ti}$ gives the trace inequality
$$
 |\operatorname{tr}T|^2\le\operatorname{rank}(T)\|T\|_F^2 .
$$
Summing and testing the ideal
projector shows that the half diamond error is at least
$$
  \sum_{ead}w_{ead}(1-\min(k,b_e)/k)\ \ge\ 1-B/k,\qquad B=\max_e b_e .
$$
A largest fiber of a single known loss already gives a perfect
code of dimension $B$. If singleton fibers carry total probability
at least $\delta$, the weighted bound gives error at least
$\delta(1-1/k)$. The mass depends only on the encoded maximally mixed
state since summing over the decoder Kraus index preserves the
predecoder branch trace. This argument includes mixed encoders.

For a fivefold crop, packing for one fixed loss bounds $B$.
Simultaneous recovery needs retained injectivity and a histogram
estimate for every allowed disk. In the opposite-corner construction
an erased disk containing both identifying offsets of a row makes
that row a singleton fiber. A disk covering several such witnessing
pairs bounds $\delta$ below by their combined encoded probability.
These are geometric inputs separate from the channel results. The
finite source differs from the whole-tiling and periodic constructions
of [Li and Boyle](https://arxiv.org/abs/2311.13040).

## Coherent location and packed survivors

Specify a controlled router whose erased and retained outputs are
identified with common bases using fixed padding or permutations.
With the location control prepared in $\sum_s\alpha_s|s\rangle$ the
router sends
$$
 |w_x\rangle\longmapsto
 \sum_s\alpha_s|s\rangle_F|R_s(x)\rangle|E_s(x)\rangle .
$$

- With $F$ coherently accessible, apply the grouping theorem to rows
  $(s,x)$ with retained labels $(s,R_s(x))$ and amplitudes
  $\alpha_s a_x$. If each $R_s$ is injective, the optimum uses the
  pooled histograms $P_i(e)=\sum_s|\alpha_s|^2P_{i,s}(e)$.
  Exact recovery at each known location implies a perfect coherent
  decoder. The converse fails. For words $01,10$, either known
  one-site loss dephases. An equal superposition of the two routes
  with $F$ retained gives identical uniform pooled histograms and
  therefore exact recovery.
- If $F$ is measured and supplied as a classical flag, conditional
  grouping gives multiplier $\sum_s|\alpha_s|^2H_s$. The same
  conditional reference bound proves optimality for fixed location
  probabilities. If a location is chosen adversarially and supplied,
  the error is the maximum of its individual location optima.
- If $F$ is discarded and the ports supply no address, its anonymous
  mixture requires cross-location overlaps. Let $K_{s,e}$ denote
  the Kraus maps on the logical input, including nonzero route
  weights. Exact correction is equivalent to every
  $K_{s,e}^*K_{t,f}$ being scalar. For necessity, a correct recovery
  isometry sends every branch to the ideal ket tensored with a tag
  independent of the logical input. Taking overlaps yields the
  scalar condition. Conversely the scalars are the Gram matrix of
  tags. The branch images then admit an isometry to the corresponding
  kets tensored with these tags, because all their overlaps agree.
  Equality of the histograms at each location checks only the
  same-location blocks of this criterion.
  See [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034).
- If the control is itself a quantum input to be preserved, grouping
  uses $(s,i)$ as the joint logical letter. Exact recovery then
  requires histogram agreement across every pair of joint letters.

**Sharp example.** Use the four strings
$(a,\neg a,a\mathbin{\mathrm{xor}}i)$ for logical bit $i$ and
uniform sample $a$. Losing either of the first two sites gives a
fair lost bit, and the retained bits identify $i,a$. Now compact
the survivors into ordered ports with no addresses. In coordinates
$(b,b\mathbin{\mathrm{xor}}i)$ the two locations differ by a logical
bit flip and share the independent fair syndrome $b$. The anonymous
output on $|v\rangle\langle z|$ has entries zero between different
$b$ blocks and
$(v_i\overline{z_j}+v_{1-i}\overline{z_{1-j}})/4$ in the same block.
The two basis inputs therefore become identical, giving error at
least one half by the triangle inequality. Discarding the syndrome
gives $(\rho+X\rho X)/2$, attaining one half since the half diamond
distance of two channels is at most one. Lean checks the entries
and basis collision.

**A sufficient spatial condition.** If all candidate disks lie
inside a known disk $U_*$ and the receiver can address the common
sites outside $U_*$, use just those sites. Routing acts only on
their complement, and tracing out the outputs of any trace-preserving
operation there leaves the same partial trace on the common sites.
This gives the ordinary $U_*$-erasure channel whether the routing
is coherent or incoherent. For radius $s$ with centers within distance
$d$ of a given center, take radius $s+d$. This extends the geometric
guarantee when the enlarged disk lies in its regime. The packed
example prevents inferring an anonymous guarantee from the
known-location bounds alone. The optimum for a specific fivefold
crop under routing without addresses remains open.

## Tie-sensitive control and verification

On a horizontal diameter of the square internal window $[-1,1]^2$,
take row coordinates $0,1/2$ and tests at offsets $-1,1,3/4$.
Erase the first two tests and keep the third. Closed edges give
rows $111,100$, disjoint singleton-letter histograms and error one
half. A common positive first-coordinate perturbation gives
$101,100$, identical histograms and zero error. The retained bit
distinguishes the rows under either rule. The closed $11$ outcome
is confined to a tie line, so a cone estimate requiring every
outcome to have open support cannot apply. This finite square-window
test is separate from the fivefold geometry.

[ZoomDecoder](../../TDCSG/Physics/ZoomDecoder.lean) proves the basis
split, partial trace, normalized grouping and logical matrix entries.
[ZoomDecoderOptimal](../../TDCSG/Physics/ZoomDecoderOptimal.lean) proves
the reference fidelity comparison and record-radius specialization.
[ZoomDecoderConverse](../../TDCSG/Physics/ZoomDecoderConverse.lean)
proves the fiber rank and trace bounds and the dimension and singleton
inequalities. [ZoomDecoderLocation](../../TDCSG/Physics/ZoomDecoderLocation.lean)
checks the three-bit channel. The operational diamond-norm argument,
general controlled-router analysis, Stinespring interpretation and
geometric applications are written proofs.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.ZoomDecoderConverse TDCSG.Physics.ZoomDecoderLocation
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/ZoomDecoder.lean
```

The [script](../../scripts/physics/ZoomDecoder.lean) displays both sets of
words, checks retained injectivity and the tie-dependent Gram
coefficients, and prints the main theorems' axioms.
