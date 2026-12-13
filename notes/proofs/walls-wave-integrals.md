# High-frequency plane wave integrals

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $D\subseteq\mathbb C$ be Borel with finite planar area $\lambda(D)$.
For a finite family $(a_j)_{j\in J}$ of complex parameters and a sequence
$k_n\to+\infty$, define

$$
W_n(z)=\sum_{j\in J}\exp\!\left(2\pi i\operatorname{Re}(k_n a_j z)\right).
$$

If every $a_j$ is nonzero, then $\int_D W_n\,d\lambda\to0$. If the
parameters are pairwise distinct, then
$\int_D |W_n|^2\,d\lambda\to |J|\lambda(D)$. These limits are formalized as
`tendsto_setIntegral_waveSum` and `tendsto_setIntegral_norm_waveSum_sq`.
[Lean proof](../../TDCSG/Walls/WaveIntegrals.lean)

## Vanishing integral

The indicator of $D$ is integrable because $D$ has finite area. For a
nonzero parameter $a$, use the frequency $-k_n\overline a$ in Mathlib's
Riemann–Lebesgue lemma. With the real Euclidean inner product on
$\mathbb C$, the Fourier phase $-\langle z,-k_n\overline a\rangle$ equals
$\operatorname{Re}(k_naz)$. The norm of this frequency is $|k_n||a|$, which
tends to infinity. The lemma therefore gives
$\int_D\exp(2\pi i\operatorname{Re}(k_naz))\,d\lambda\to0$. Sum these
limits over $j$. Each wave has modulus one, so integration commutes with
the finite sum on $D$.

## Squared norm

Multiplying $W_n$ by its complex conjugate and taking real parts gives

$$
|W_n(z)|^2=\sum_{j,l\in J}
\operatorname{Re}\exp\!\left(2\pi i\operatorname{Re}(k_n(a_j-a_l)z)\right).
$$

Each diagonal term is one and hence contributes $\lambda(D)$ for every
$n$. For $j\ne l$, injectivity gives $a_j-a_l\ne0$. The single-wave
limit applies to this difference, and taking real parts preserves the
limit. Summing yields the claimed squared-norm limit. In particular it
is positive for a nonempty family and a set of positive area.
