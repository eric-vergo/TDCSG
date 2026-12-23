# Spin-flip identities for increasing survivor order

Eric Vergo, OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $V(i;x_0,x_1,x_2)$ be the amplitudes of two three-bit codewords.
The identities hold for every complex tensor of this shape, with no
normalization or orthogonality assumptions. At loss $t$,
`TDCSG.Walls.SpinQuartic.increasing V t` is the $4\times4$ matrix $M_t$.
Its rows give the two surviving bits in increasing site order. Its columns
give the reference bit $i$ followed by the lost bit $x_t$. Both pairs use
lexicographic order $00,01,10,11$. The three `increasing_apply_zero`,
`increasing_apply_one`, and `increasing_apply_two` theorems give the
entries. The identification `keptEquiv` and theorem `flatten_eq_cut` match
these entries to the hidden-loss decoder branches.

Put $J=\varepsilon\otimes\varepsilon$ with $\varepsilon_{01}=1$,
$\varepsilon_{10}=-1$, and zero diagonal. The definition `sharp` takes $X$
to $JX^{\mathsf T}J$. Its entry at row $r$, column $c$ is
$(-1)^{|r|+|c|}X_{\bar c,\bar r}$, where bars complement both bits and
$|r|$ counts the ones in $r$. Write

$$
K_t=M_t^\# M_t,\qquad H_t=\operatorname{tr}K_t,\qquad
p_t=\operatorname{tr}(K_t^2),\qquad d_t=\det M_t.
$$

The definitions are `kernel`, `quadratic`, and `quartic`.
The spin flip reverses products, fixes the identity, commutes with
adjoint and is an involution by `sharp_mul`, `sharp_one`,
`sharp_conjTranspose` and `sharp_sharp`.

The determinant expansion in `increasing_det_relation` gives
$d_0-d_1+d_2=0$. Reindex both matrix axes by `Fin 4`, expand along
row zero, and use the $3\times3$ determinant formula for each minor.
The theorem `increasing_quadratic_eq` gives the common trace $H$.
The theorem `increasing_quartic_relation` gives

$$
2(p_0+p_1+p_2)=3H^2.
$$

The trace proofs expand the finite matrix products using `sharp_apply`
and normalize the resulting complex polynomials in the sixteen
amplitudes.

The signs match Luque and Thibon’s equations (5)–(10) with binary
coefficients in the order $(i,x_0,x_1,x_2)$. Their $L=d_0$ and
$N=d_2$ use the orders above. Their $M=-d_1$ interchanges the two
column bits at the middle loss. Their degree-two $H$ uses one term
per complementary pair of binary indices. The trace here uses both
members of each pair and is twice their $H$. The second trace
moment identity follows from the Lean expansion.
[Luque and Thibon, *The polynomial invariants of four qubits*](https://arxiv.org/pdf/quant-ph/0212069)

Cyclic routing differs at loss one by the transposition of survivor rows
$01$ and $10$. It reverses $d_1$ by `cyclic_det_one`, so the cyclic
determinants sum to zero by `cyclic_det_relation`. The product $K_t$
is unchanged by `cyclic_kernel_eq`. The downstream probe gives amplitude
one when $x_0=i$ and $x_1=x_2$, and zero otherwise. Its middle increasing
matrix is the identity, and its middle cyclic determinant is $-1$.
The alternating sum of its cyclic determinants is $2$. Its quadratic
trace is $4$ and its increasing quartic moments are $16,4,4$, checked
directly.

Suppose $H=0$, $d_1\ne0$, and $p_t=c d_t$ for all three losses with a
common $c\ne0$. The trace moment identity gives $\sum_t p_t=0$, hence
$\sum_t d_t=0$. Subtracting the alternating sum gives $2d_1=0$. This
is `no_common_ratio`. Application to decoder saturation requires deriving
these hypotheses from the equality cases of the leakage and decoder
bounds.

The public check imports `TDCSG` and checks the probe and theorem axiom
sets. Further tests can instantiate the identities on the chiral encoder
and relate the residual of the common-ratio equations to the score
deficit. [Downstream Lean checks](../../scripts/walls/SpinQuartic.lean)
