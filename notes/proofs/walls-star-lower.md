# Word length in the star encoding

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $P(a)=\sum_j a_j\zeta^j$ and $I(a)=\sum_j a_j\zeta^{2j}$ for the
physical and internal projections of an integer label in five directions,
where $\zeta=e^{2\pi i/5}$. Set $E=\zeta-\zeta^2$,
$\tau=\varphi-1$ and $D_n=2E\tau^n$. For a seed $t$ define
$$
 X_n(a)=t+D_n I(a).
$$
Call $t$ nonresonant if every unrestricted word fixing $t$ acts as the
identity everywhere. This holds at both $0$ and $-E$.

The [lower bound](../../TDCSG/Walls/StarLower.lean) applies to every actual
word of length $L$ carrying $X_n(a)$ to $X_n(b)$ at any radius,
including words with inactive turns. For every nonresonant seed,
$$
 L\ \ge\ 2\varphi^n\,|P(a)-P(b)|.
$$
Thus the same estimate applies to the critical cloud based at $-E$ and
to the depth-sixteen vertex code based at $0$. No restriction on the
size of the offset is needed for this direction of the estimate.

## What one letter costs

Discard the inactive letters of the actual trajectory. The remaining
unrestricted word acts by $g(z)=\zeta^d z+P(u)$ with
$$
 P(u)=\zeta^d-1+2P(v),\qquad |I(u)|\le |1-\zeta^2|L.
$$
To see this, prepend a turn about $c=\pm1$ to a word with phase $d$.
The new phase $j=d\pm1$ changes the translation label by
$c(e_d-e_j)$. The internal length of this difference is $|1-\zeta^2|$.
The congruence follows by subtracting $\zeta^j-1$ from the new translation
and observing that $c+1$ is even.

If $g$ fixes $t$ and $t+1=P(a)$, the congruence forces $a$ and its
cyclic shift by $d$ to differ modulo two by a constant label. Indeed,
the kernel of $P$ consists of the constant labels. The labels for
$t=0,-E$ are respectively $e_0$ and $e_0-e_1+e_2$. Neither parity pattern
can agree with its complement after a shift, since there are five entries.
Neither is fixed by a nonzero shift, since five is prime. Thus $d=0$,
and the fixed point forces the translation to vanish. The
[affine proof](../../TDCSG/Walls/StarLowerAffine.lean) checks these five
possible phases directly.

## Recovering the physical displacement

Each translation by $D_n I(a)$ belongs to the unrestricted word group
because $\tau^n I(a)\in\mathbb Z[\zeta]$. Precede $g$ by this translation
and follow it by translation by $-D_n I(b)$. The composite fixes $t$,
so nonresonance makes it the identity. Consequently
$P(u)=D_n I(b-a)$.

Under $\zeta\mapsto\zeta^2$, the internal projection $I(b-a)$ becomes
$\overline{P(b-a)}$, $E$ becomes $\zeta^2-\zeta^4$ and $\tau$ becomes
$-\varphi$. The Lean proof implements these changes with label
permutations and the golden step. This gives
$$
 |I(u)|=2|1-\zeta^2|\varphi^n |P(b-a)|.
$$
The positive chord length cancels against the one-letter bound.
