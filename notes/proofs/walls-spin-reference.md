# Nine reference spins restore the tenfold qubit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At order ten and $r\ge U_{10}$, fix a known active seed. Take an
unencoded data qubit and $m$ ordered reference spins in a fixed state
independent of the input. All travel at that site under the same
unknown lifted word. No spins are erased. The decoder gets one copy of
the joint state and a classical pixel label. It has no further access
to position, to a coherent position register or to the word. The
[earlier model](walls-spin-resolution.md) supplied the exact spin projector
as classical information.

If one pixel contains a nonempty relatively open patch of the active
core, the largest guaranteed pure-state fidelity over every lifted
word and every unit input is
$$
F_m=\begin{cases}
(1+\cos(\pi/(m+2)))/2,&0\le m\le8,\\
1,&m\ge9.
\end{cases}
$$
[SpinReference](../../TDCSG/Walls/SpinReference.lean) proves
`patch_fidelity_iff`. For any countable measurable partition with
measurable singletons, `ae_fidelity_iff` gives the formula at almost
every active seed, simultaneously for every $m$. Each result uses ten
actual lifts to one pixel, with all ten possible slopes. Costs are
unbounded and the endpoints may differ.

## Channel and reduction

In the moving frame the lift acts by $\operatorname{diag}(s,\bar s)$,
with slope $z=s^2$ and $z^{10}=1$. Count **zeros** modulo ten. For
total weight $w\equiv j+1$ the joint scalar is
$$
 s^w\bar s^{m+1-w}=\bar s^{m+1}z\,z^j.
$$
Lean checks this identity in `collective_phase`. Discard the common
factor. Write $a_j$ for the norm of the pure reference projected to
charge $j$. The joint input in sector $j$ then has amplitudes
$z^j(a_j v_0,a_{j+1}v_1)$ on the two data bits, using cyclic indices.

[SpinReferenceBasic](../../TDCSG/Walls/SpinReferenceBasic.lean)
starts in this charge basis. `Profile` requires nonnegative amplitudes
of squared sum one, with $a_j=0$ for $j>m$. `Decoder` is an arbitrary
complex isometry on the twenty columns, expressed by their full Gram
matrix, with output a qubit and a finite environment. Projecting the
output qubit onto the input and summing squared norms over the
discarded environment gives `score`. Each pixel may select its own
isometry. Preparation and decoding can depend on the seed.

The passage between full tensor coordinates and this model is a
written argument. For each occupied charge choose its normalized
projection as basis vector. These vectors are orthonormal because
distinct charges have disjoint supports. The transported reference
only uses these vectors, and its internal phases are included in them.
Conversely every allowed profile is realized by putting amplitude
$a_j$ on the word with $j$ initial zeros and $m-j$ ones. To restrict
or extend an isometry, keep the occupied columns and assign unused
basis elements distinct new environment labels. A finite family of
channel operators $K_e$ with $\sum_e K_e^* K_e=I$ gives exactly such
an isometry by stacking their output vectors. The general representation
of quantum channels by these operators is outside the Lean statement.

## Why the bound is sharp

For a fixed pure reference put $C=\sum_j a_j a_{j+1}$.
[SpinReferenceAverage](../../TDCSG/Walls/SpinReferenceAverage.lean)
uses the same two probes $(1,\pm1)/\sqrt2$ for every decoder.
Averaging over the ten slopes cancels all terms between different
total charges by the geometric sum. In each sector the sum of the two
scores is at most $(a_j+a_{j+1})^2/2$. This follows from
$|ax+by|^2\le(a+b)(a|x|^2+b|y|^2)$ for $a,b\ge0$, applied to the
two output coordinates, and unit column norms. Summing over sectors
and dividing by two gives $(1+C)/2$. Since the probes are common,
`mixture_bound` proves the same optimized ceiling for finite mixtures
even when the decoder learns the preparation label.

[SpinReferenceDecoder](../../TDCSG/Walls/SpinReferenceDecoder.lean)
keeps the data bit and discards $j$. The matrix-unit theorem
`keep_entry` preserves both populations and multiplies both coherences
by $C$. For $x=|v_0|^2$ and $y=|v_1|^2$ the fidelity is
$x^2+y^2+2Cxy$, minimized at $x=y=1/2$. Thus `fixed_iff` is sharp.
By `fixed_perfect_iff`, exact recovery requires and suffices that all
ten amplitudes agree. From nine spins, `exists_identity` gives the
identity on each matrix unit for every lift. By linearity this also
preserves entanglement with an untouched finite system.

[SpinReferencePath](../../TDCSG/Walls/SpinReferencePath.lean)
optimizes $C$. For $m<9$, use $w_j=\sin((j+1)\pi/(m+2))$ on
$0\le j\le m$, zero elsewhere. For $m\ge9$ take $w_j=1$.
On the support, $w_{j-1}+w_{j+1}=2\lambda w_j$, where $\lambda$
is the cosine in the formula above or one for the full cycle.
Writing $a_j=w_j u_j$ gives
$$
 2(\lambda-C)=\sum_j w_jw_{j+1}(u_j-u_{j+1})^2.
$$
Taking $u$ constant with the correct normalization gives equality.

## Checks and limits

The focused build is `lake build TDCSG.Walls.SpinReference`. At $U_{10}$
with seed zero and the Boolean half-unit-ball pixel, downstream checks
give $F_0=1/2$, $F_1=3/4$, exclude perfect recovery at eight and recover
the off-diagonal matrix unit at nine. Axiom checks on the minimax and
matrix-unit theorems report only `propext`, `Classical.choice` and
`Quot.sound`.

Independence from the data allows entanglement among reference spins.
A further written consequence rules out every finite pure product
reference for perfect correction. Equal charge norms imply zero overlap
with the one-step translate by the sum of tenth roots. For a product
state that overlap, up to phase, is a product of factors
$1-p_i+p_i\exp(2\pi i/10)$ with $0\le p_i\le1$. Each factor is nonzero.
Encoding data into the reference before transport changes the problem.
A next test is whether equal charge weights can survive one known
reference loss, including the coherences between the two lost-bit branches.
