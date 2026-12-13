# Four distinguishable uncoloured phases

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix positive integers $p,q$. At pair budget $\lfloor pF_{k+2}/q\rfloor$,
write the observable centres in coordinates $z=(c+1)/(2\tau^k)$ with
$\tau=\varphi-1$. **One fixed observation disk distinguishes the four
stages.** Once $k$ and $l$ are sufficiently large, their patches in
that disk agree exactly when $k\equiv l\pmod4$, even if the two disk
radii in the original dynamics differ.

## How to choose the observation disk

Write $S$ for the [left window](walls-window.md) and $D_k$ for the
[right layer](walls-coset.md). The limiting pattern is $X_k=S\cup D_k$.
The unique weight-zero label $b$ with $P(b)=5z$ for a point of $X_k$
satisfies

$$
qG(b)\le 10p(2+\tau),\qquad
(b_j\bmod 5)_j=(0,\ldots,0)\quad\text{or}\quad(-3^k,\ldots,-3^k).
$$

These conditions also suffice. In the zero class divide the label by
five and use homogeneity of $G$. The other class gives $D_k$ directly.
Consequently $X_k\cap X_l=S$ whenever the stages differ modulo four.
Also $X_{k+2}=-X_k$ since negation preserves the gauge and $3^2\equiv-1$
modulo five.

Choose one point $z_i\in D_i$ for each $0\le i<4$, possible at every
positive scale. Use $R=1+\sum_i|z_i|$. Each point belongs to just one
phase and all four are in the closed disk of radius $R$. The
[finite-pattern theorem](../../TDCSG/Walls/CycleLimit.lean) gives exact
agreement with $X_k$ on that disk from some stage onward. This proves
the claim for the actual finite patterns. See
`eventually_observablePattern_eq_iff` in
[CycleGeometry.lean](../../TDCSG/Walls/CycleGeometry.lean).

## Geometry and exact returns

Each $X_k$ has bounded gaps since it contains $S$. Multiplication by
five puts it inside the left window at scale $5p/q$. That window and
its difference set are [uniformly discrete](walls-model.md), giving
the same separation properties after rescaling. Thus $X_k$ is Delone
and Meyer. Any period $t$ would put all $nt$ in $X_k$ since $0\in S$.
The labels of $5nt$ would be $n$ times the label of $5t$. Their
internal projections are bounded, forcing the latter label to vanish
by injectivity. Hence each phase is aperiodic.

If $q\nmid p$, every closed observation disk admits a relatively dense
set of translations repeating **all four patches simultaneously**.
Use shifts $P(a)$ with $a$ of weight zero and $|P^\star(a)|$ small.
They preserve left membership throughout the disk by the
[left return argument](walls-model.md). On the right they add $5a$
to the label and preserve every residue. If $5|P^\star(a)|<1$,
the labels that could pass the window test before or after the shift
have internal norm at most $10p\varphi+1$. Their physical projections
also lie in a bounded disk, so there are only finitely many candidates.
None lies on the right window boundary. Continuity therefore gives
one positive tolerance preserving every decision, including absences.
The shifts meeting both tolerances have bounded gaps.

If $p/q=n$ is integral, the five points $n(\zeta^i-\zeta^{i+1})$
lie in $S$. Any translate of all five inside $X_k$ would, after
dilation by five, put the corresponding pentagon of scale $5n$ in
the left window of that scale. The [unique occurrence
theorem](../../TDCSG/Walls/DecagonRegular.lean) forces the translation
to vanish. A disk containing these points has no nonzero return.
This proves the repetition criterion for the whole union.
