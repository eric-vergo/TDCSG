# How much of a Bell pair survives one known loss?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**The largest Bell overlap guaranteed at all three sites is
$(2+\sqrt3)/4$.** The six words of the width-three switch table, with
the middle column reversed, attain the optimum over the entire binary
cube. Exact correction needs at least four physical qubits even with
unrestricted support. Consequently a directed double occurrence walk
supporting an exactly correcting code of dimension $k\ge2$ must have
width $m\ge2k$.

[Lean statement](../../TDCSG/Tiling/SpinFlip.lean) ·
[Six-word encoder](../../TDCSG/Tiling/SpinFlipExample.lean) ·
[Orbit and switch tests](../../scripts/tiling/SpinFlip.lean) ·
[Support tests](../../scripts/tiling/SpinFlipExample.lean)

## Experiment

Fix an isometry from one logical qubit to three physical qubits. Feed
it half a normalized Bell pair. Lose one physical qubit, disclosing its
position to the receiver. The receiver may choose a different
[decoder](../../TDCSG/Tiling/DistanceRecovery.lean) for each loss. It
acts on the whole surviving register and has an arbitrary finite
environment and an orthogonal failure output. Score the squared overlap
with the original Bell pair after discarding the environment. Failure
contributes zero. In the notation of [`bell`](../../TDCSG/Tiling/SpinFlipBasic.lean)
the score is
$$
F=\frac14\|\operatorname{env}_{00}+\operatorname{env}_{11}\|^2.
$$
The sum is coherent before taking the norm. The norm sums over the
lost bit and discarded register. The factor $1/4$ comes from preparing
and testing the Bell pair. `worst_site` selects a site before the decoder
and its environment. `optimal` proves a maximum over encoders with a
separate decoder at each site.

## A shadow inequality and the short registers

At site $t$ let $A,B,C$ denote the two diagonal blocks and the $01$
block of the branch Gram matrix. Entries use the inner product
conjugate-linear in the first argument. Define
$$
L_t=\tfrac14\|A-B\|_F^2+\|C\|_F^2.
$$
The Frobenius norm squares and sums the moduli of all entries. The
probe `cross_probe` puts the logical basis on $000,100$. One entry of
$C$ is then one, despite disjoint support.

For orthonormal columns $v,w$ put $f=v\otimes w$. Let $S_t$ interchange
the two copies of bit $t$. These commuting involutions preserve inner
products. For $P=\prod_t(1-S_t)$, $8\langle f,Pf\rangle=\|Pf\|^2$.
A single swap contributes $\operatorname{Tr}(AB)$ by summing over the
other bits. A double swap contributes $\|C\|_F^2$ at the remaining
site since it is that swap followed by exchange of both words.
The full exchange contributes $|\langle v,w\rangle|^2=0$. Thus
$$
0\le1+\sum_t(\|C\|_F^2-\operatorname{Tr}(AB)).
$$
The difference inside the sum equals $L_t-\|(A+B)/2\|_F^2$.
The mean has trace one, so its squared norm is at least $1/2$ by
squaring the two diagonal deviations from $1/2$. Hence
$\sum_t L_t\ge1/2$ and some $L_t\ge1/6$.

[`shadow`](../../TDCSG/Tiling/SpinFlipShadow.lean) proves this directly.
Exact recovery makes all matrix units scalar on the logical space,
so `leak_zero` gives $L_t=0$. For two sites the two differences above
cancel by complementary swaps, although exact correction would make
each at most $-1/2$. For one site its swap is full exchange. With no
sites the two columns cannot be orthogonal unit vectors.
`four_le` covers all four lengths. `SwitchCode.dimension_le_of_two_le`
combines this obstruction with the
[walk theorem for larger dimensions](../../TDCSG/Tiling/SwitchCodeBound.lean).

## From leakage to a Bell test

Write $X_{ia}$ for the decoded branch with logical input $i$ and lost
bit $a$, including the failure output. Put $y_a=\sum_i (X_{ia})_i$,
where the subscript on the right selects the successful logical output.
Let $Y_{ia}=|i\rangle\otimes y_a$ with zero failure component, and set
$d^2=\sum_a\|y_a\|^2=4F$. The comparison vectors require no division
when $F=0$.

Index the four branches by $p=(i,a)$, write $\bar p=(1-i,1-a)$ and
$s_p=(-1)^{i+a}$. For families $X,Y$ form
$$
G(X,Y)_{pq}=\langle X_p,Y_q\rangle+
s_ps_q\overline{\langle X_{\bar p},Y_{\bar q}\rangle}.
$$
The second term flips both qubits and conjugates. The register
calculation uses no physical implementation of this operation.
[Direct expansion](../../TDCSG/Tiling/SpinFlipDensity.lean) gives
$$
G(X,X)=\begin{pmatrix}I+A-B&2C\\2C^*&I+B-A\end{pmatrix},
\qquad
\operatorname{Tr}(G(X,X)^2)=4+8L_t.
$$
The decoder preserves
the branch Gram matrix. The traces of its diagonal blocks are
one and the cross block has trace zero. The
[projection identities](../../TDCSG/Tiling/SpinFlipDecoder.lean) give
$G(Y,Y)=d^2I$ and $\Re\operatorname{Tr}G(X,Y)=2d^2$.

Diagonalize $G(X,X)$ and call its eigenvalues $2x_i$.
For each unit eigenvector $u$, combine the two sums
$\sum_p u_p X_p$ and $\sum_p s_p\overline{u_p}X_{\bar p}$ in an
orthogonal direct sum. Their combined squared norm is $2x_i$.
The corresponding vector for $Y$ has norm $d$. The real part of
their inner product is the real part of the matching diagonal entry
of $G(X,Y)$ in that basis. Cauchy–Schwarz and trace invariance give
[`spectral_bound`](../../TDCSG/Tiling/SpinFlipSpectral.lean) and
`decoder_bound` in the form
$$
x_i\ge0,\qquad \sum_i x_i=2,\qquad
\sum_i x_i^2=1+2L_t,\qquad
2d^2\le\sqrt2\,d\sum_i\sqrt{x_i}.
$$

For $L_t\ge1/6$ the second moment is at least $4/3$.
To check the [sharp scalar inequality](../../TDCSG/Tiling/SpinFlipScalar.lean)
suppose $\sum_i\sqrt{x_i}\ge1+\sqrt3$. Put $s=\sqrt3$ and
$z_i=s\sqrt{x_i}$. Then $\sum_i(z_i-1)^2\le(s-1)^2$, so every $z_i\le s$.
It follows that
$$
4\le 9\sum_i x_i^2-8
=\sum_i(z_i^2-1)^2
\le(s+1)^2\sum_i(z_i-1)^2\le4.
$$
Equality forces both $\sum_i\sqrt{x_i}=1+\sqrt3$ and
$\sum_i x_i^2=4/3$. Thus $F\le(2+\sqrt3)/4$ at this site.
If the code guarantees the optimum, `at_threshold` rules out
$L_t>1/6$ anywhere. The shadow inequality now forces $L_t=1/6$
everywhere by `optimal_leak`.

## Attainment and geometric support

Let $e_j$ be the word with its only one at $j$, and $p_j=\omega^j$
for $j=0,1,2$ and $\omega=(-1+i\sqrt3)/2$. The encoder sends the two
basis states to
$$
3^{-1/2}\sum_j |e_j\rangle,\qquad
3^{-1/2}\sum_j p_j|\overline{e_j}\rangle .
$$
For loss $t$ the two diagonal blocks are $\operatorname{diag}(2,1)/3$
and $\operatorname{diag}(1,2)/3$. Only $C_{01}=-p_t/3$ is nonzero.
Thus $L_t=1/6$. Put $q=1/\sqrt3$, $u=(1+q)/2$ and $v=(1-q)/2$.
In order $00,01,10,11$ prescribe the four decoded branch vectors as
$$
u|00\rangle-\overline{p_t}v|11\rangle,\quad q|01\rangle,\quad
q|10\rangle,\quad u|11\rangle-p_tv|00\rangle.
$$
Since $u^2+v^2=2/3$ and $2uv=1/3$, their Gram matrix matches exactly.
[`gram_iff_isometry`](../../TDCSG/Physics/SiteDecoderGram.lean)
extends this prescription to the whole register. The failure branch
vanishes on all four inputs. The score is $(u+q)^2/2=(2+\sqrt3)/4$,
as checked in `sixWordCode_bell_no_failure`.

Starting at $010$, flip bits $0,1,2,0,1,2$. The rows before each
step are exactly the six occupied words. `sharp_on_table` checks the
same maximum under this support constraint. `optimal_orbit` uses
[common_walk](switch-synthesis.md) to realize the six words as the
full stable partition menu on a prescribed fivefold necklace orbit
and to install the corresponding masked sensor table outside the
supplied exclusion. Width three counts qubits. The geometry supplies
the words. The amplitudes, phases, coherent preparation and choice of
decoder are additional data.

## Context and limits

The swap argument is the three-site instance of shadow positivity.
See [Rains, section 3](https://arxiv.org/pdf/quant-ph/9611001)
and the marginal form in
[Huber, Eltschka, Siewert and Gühne, equation 1](https://arxiv.org/pdf/1708.06298).
With the reference first, the encoder state follows from the conjugate
of [Higuchi and Sudbery’s four-qubit state](https://arxiv.org/pdf/quant-ph/0005013)
by flipping the reference and applying $\operatorname{diag}(1,p_j)$
to each physical qubit. This comparison is algebraic context.
[Lewis](https://arxiv.org/pdf/2611.05757) studies mean entropy across
balanced cuts. The objective here is a guaranteed Bell test with a
disclosed erasure. The proofs use no external entropy result.
No priority claim is made. The [arbitrary-reference bounds](spin-reference.md)
extend the optimum to all finite reference systems and compare two
choices of phases in the written calculation for hidden cyclic losses.
Classifying all optimal encoders and optimizing loss with survivors in
increasing order remain open here.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling TDCSG.Tensor.SwitchSynthesis
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false scripts/tiling/SpinFlip.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false scripts/tiling/SpinFlipExample.lean
```
