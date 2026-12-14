# Six representatives in the closed order-ten overlap

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Put $\eta=e^{i\pi/5}$, $\zeta=\eta^2$, $p=(\eta-1)/(\eta+1)$, and
$U_{10}=\sqrt{34-14\sqrt5}$. The six representatives are
$\sqrt5-2,0,2-\varphi,\varphi-1,p,3p$. All belong to the closed overlap
at $U_{10}$ and hence to the active core at every $r\ge U_{10}$.

The four real representatives lie in $[0,\varphi-1]$. Both distances to
the centres $-1$ and $1$ are at most $\varphi < 41/25 < U_{10}$.
For the remaining two points, $|\eta|=1$ and $\operatorname{Re}\eta=\varphi/2$
give $|a\eta-b|^2=a^2+b^2-ab\varphi$ for real $a,b$. In particular
$|\eta+1|^2=2+\varphi$. The two numerators for $p\pm1$ over $\eta+1$
are $2\eta$ and $-2$. For $3p\pm1$ they are $4\eta-2$ and $2\eta-4$.
The squared distances are therefore $4/(2+\varphi)$ for $p$ and
$(20-8\varphi)/(2+\varphi)$ for $3p$. Both are at most $(41/25)^2$
by $\varphi\ge 8/5$.

The first four right-centre offsets have explicit integer labels in
$\mathbb Z[\zeta]$, using $\zeta+\zeta^4=\varphi-1$. The last two offsets
become $-2$ and $2(-\zeta^3-2)$ after multiplication by $1+\eta$, since
$\eta=-\zeta^3$. These are the inputs to the half-turn and fifth-turn
residue tests for affine returns.

The statements in [GoldenIsotropySeeds.lean](../../TDCSG/Walls/GoldenIsotropySeeds.lean)
are `seed_mem_activeCore`, `seed_sub_one_half` and `seed_sub_one_fifth`.
