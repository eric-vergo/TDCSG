# A six-word encoder for known loss of one qubit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

One isometric qubit encoder uses exactly the width-three standard switch
table with its middle bit reversed. For every known erased bit, the
squared leakage is $1/6$ and a surviving-register decoder with a binary
environment attains Bell overlap $(2+\sqrt3)/4$. Its failure summand
vanishes on every reachable branch.

## Encoder and erased-bit Gram matrix

Let $e_t$ be the word with a single one at $t$ and let $\bar e_t$ be
its bitwise complement. Set $q=1/\sqrt3$ and
$(p_0,p_1,p_2)=(1,\omega,\omega^2)$ with
$\omega=(-1+i\sqrt3)/2$. The logical zero column has amplitude $q$
at each $e_t$ and the logical one column has amplitude $q p_t$ at
each $\bar e_t$. Both columns have unit norm and their supports are
disjoint. The standard switch rows are $000,100,110,111,011,001$.
XOR by $010$ gives the union of the two column supports in switch
order.

Including the reference qubit gives a form of the Higuchi–Sudbery state.
Starting from their state, flip the reference bit, multiply each
physical one at $t$ by $\overline{p_t}$, and exchange physical sites
$1$ and $2$. Lewis's result concerns the mean entropy of balanced
cuts. [Higuchi and Sudbery, Sections 3–4](https://arxiv.org/pdf/quant-ph/0005013)
[The most entangled states of four and seven qubits](https://arxiv.org/abs/2611.05757)

For a loss at $t$, write $v_a$ and $w_a$ for the two logical
columns sliced at erased bit $a$. In order $v_0,v_1,w_0,w_1$ their
squared norms are $2/3,1/3,1/3,2/3$. The only off-diagonal pair
with nonzero inner product is $\langle v_0,w_1\rangle=-p_t/3$
and its conjugate transpose. The two shared surviving words are
the single excitations at the other sites. The sum of their phases
is $-p_t$ since $p_0+p_1+p_2=0$. For the squared leakage, the
difference of the logical diagonal blocks contributes $1/18$ and
the cross block contributes $1/9$.

## Decoder from the Gram matrix

Let $u_{i,a}$ be the decoded logical bit $i$ and environment bit $a$
basis vector. Set $A=(1+q)/2$ and $B=(1-q)/2$. Prescribe the four
images by
$$
v_0\mapsto A u_{0,0}-\overline{p_t}B u_{1,1},\quad
v_1\mapsto q u_{0,1},\quad
w_0\mapsto q u_{1,0},\quad
w_1\mapsto -p_t B u_{0,0}+A u_{1,1}.
$$
The identities $A^2+B^2=2/3$ and $2AB=1/3$ give the same Gram
matrix, so the branch isometry extends to a decoder on the full
surviving register. In the Bell overlap the sum of the two
equal-logical-label environment vectors has amplitude $A+q$
on the two equal-bit outcomes and zero on the other outcomes.
The result is $2(A+q)^2/4=(2+\sqrt3)/4$.

The formal statements are `sixWordCode_isCode`, `sixWordCode_support`,
`sixWordCode_leak`, `sixWordCode_bell_no_failure` and
`exists_sixWordCode` in `TDCSG.Tiling.SpinFlip`. The downstream
checks identify the literal switch table with `PatternSynthesis.row`,
check that its six rows are distinct, exclude $000$ and $111$ from
the support, and check the decoder's type and axiom dependencies.
[Lean source](../../TDCSG/Tiling/SpinFlipExample.lean)
[Downstream checks](../../scripts/tiling/SpinFlipExample.lean)
