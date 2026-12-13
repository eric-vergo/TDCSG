# A fidelity limit for a known erasure

Eric Vergo and OpenAI GPT-6.3 Astra

Take $N>0$ registers with an arbitrary alphabet. Let $e_j$ be orthonormal
encoded states indexed by natural numbers. Suppose the environment amplitudes
$v_{ij}$ after losing register $i$ and projecting the logical output onto $j$
satisfy
$$
\|v_{ij}(a)\|^2 \le \sum_{x_i=a}|e_j(x)|^2
$$
for each erased label $a$. For finite probability weights $p_j$, write
$F_i(p)=\|\sum_jp_j v_{ij}\|^2$. Then
$$
\inf_p\sum_i F_i(p)\le N-1,\qquad
\min_i\inf_p F_i(p)\le 1-1/N.
$$
In particular the fidelities cannot all equal one.

## Scope

The [definitions](../../TDCSG/Walls/InfiniteErasureBasic.lean) allow an
arbitrary type of physical labels, including uncountable alphabets.
Each $e_j$ belongs to the complex square-summable space on $N$-tuples.
Each $v_{ij}$ is a square-summable function of the lost label, with values
in an arbitrary complex Hilbert space $H$. The bound at each label is
the only decoder hypothesis. For an isometric decoder acting on the
survivors, this inequality expresses contraction by projection onto
the correct logical output.

A reference has finitely many logical labels and real nonnegative weights
summing to one on those labels. These are the squared Schmidt coefficients
of the pure state $\sum_j\sqrt{p_j}|j\rangle|j\rangle$ before encoding.
Using just these references suffices for an upper bound on any worst case
that includes them.

## Proof

In the [analytic theorem](../../TDCSG/Walls/InfiniteErasure.lean), stack
the $N$ environment vectors into $V_j=(v_{ij})_i$. For a finite set of lost
labels $F$ we have
$$
\sum_i\sum_{a\in F}\|v_{ij}(a)\|^2
\le \sum_x |e_j(x)|^2\,\#\{i:x_i\in F\}
\le N-1+\sum_{x\in F^N}|e_j(x)|^2.
$$
Indeed every tuple outside the box misses at least one position. The
last sum is at most one. Increasing $F$ gives $\|V_j\|^2\le N$. In the
other direction, for fixed $F$ the last sum tends to zero as $j$ tends
to infinity. Bessel's inequality applied to the unit vector at $x$
gives $\sum_j |e_j(x)|^2\le1$, and the box contains only finitely many
tuples.

View the stack as a real Hilbert space, using the real part of the complex
inner product. Project zero onto the closed convex hull of the $V_j$.
The resulting $w$ satisfies $\|w\|^2\le\langle w,V_j\rangle$ for all $j$.
Retain just the erased labels in $F$ to obtain $u_F$ from $w$. Apply
$2\langle a,b\rangle\le\|a\|^2+\|b\|^2$ to each retained coordinate
and Cauchy–Schwarz to the remainder. Together these yield
$$
2\|w\|^2 \le
\|w\|^2+N-1+\sum_{x\in F^N}|e_j(x)|^2
+2\sqrt N\,\|w-u_F\|.
$$
First let $j$ tend to infinity. Then let $F$ increase over finite subsets,
ordered by inclusion. The last term tends to zero by square summability,
so $\|w\|^2\le N-1$.

For every $\varepsilon>0$, the open ball of squared radius
$N-1+\varepsilon$ contains $w$ and hence a finite convex combination of
the $V_j$. Its squared norm is the total fidelity $\sum_i F_i(p)$ for
the same reference $p$ at every position. In particular
$\sum_i\inf_p F_i(p)\le N-1$. Some fixed position has infimum at most
$1-1/N$. Neither conclusion requires the infimum to be attained by a
finite reference. The case $N=1$ gives zero worst fidelity.

## Open direction involving several erased positions

The following extension remains unproved here. For a nonempty finite
family of known loss patterns $E_l\subseteq\{1,\ldots,N\}$, choose
probabilities $w_l$ and stack the environment vectors with factors
$\sqrt{w_l}$. The erased label is now a tuple on $E_l$. A physical tuple
outside a common finite box has some escaping coordinate $i$. Every
pattern containing $i$ must miss that box of erased labels. This suggests
the upper bound
$$
1-\max_w\min_i \sum_{l:i\in E_l}w_l.
$$
Conversely, a single excitation placed coherently with site probabilities
$q_i$ suggests a lower bound $1-\min_q\max_l\sum_{i\in E_l}q_i$.
The expressions agree by finite minimax duality. For all losses of $t$
registers the predicted value is $1-t/N$. One application would be to
test proposed holographic codes by treating each inaccessible boundary
region as a loss pattern.
