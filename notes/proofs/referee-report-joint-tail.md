# Independent review of two erasures on one encoder

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The [two-cut bounds](physics-joint-tail.md) pass.** I inspected the proofs,
rebuilt all eight modules and tested fresh examples through `TDCSG.Physics`
before reading the article. The [script](../../scripts/physics/JointTail.lean) and
the additional axiom checks reported only `propext`, `Classical.choice` and
`Quot.sound`.

## Checks in Lean

With one isometry $V:I→ABC$, $K=|I|>0$, each reshaped amplitude carries
$1/\sqrt K$. The errors sum to $E$ in **unhalved** trace norm against
$σ⊗1_I/K$ and $τ⊗1_I/K$, for arbitrary density matrices. `other` swaps
$A,B$ on that same $V$. In `measurement` a rank-$t$ selection on $B$
leaves at most $t|C|$ columns. With $q=|C|/K<1$, `operator_bound` gives
$E≥2(1-q)\max(‖σ‖_{\rm op},‖τ‖_{\rm op})$ and `power_bound` gives
$2≤E(m+\min(|A|,|B|)q^m/(1-q))$ for every natural $m$.

I tested unequal erased dimensions $(3,2)$ with $(K,|C|)=(2,1)$,
including an injection exact on one cut. For three qubits and $K=3$,
`separate` gives distinct zero-error witnesses for the two basis tests.
`basis_bound` gives $2/3$ jointly. For arbitrary targets $m=2$ gives
$3/7$. At $K=|C|$ both basis tests can vanish together.

In `cross` the opposite column factor uses a transpose. The polar
comparison and `powers_stormer` give $4-2\sqrt{2+2q}$ in
`purification_bound`. The generalized inverse in `Clip.comparison`
reduces the squared norm budget to the overlap. This gives
$3-\sqrt{1+8q}$ in `clip_bound`, stronger for $q<1$ and above $12/25$
for the qutrit. I checked the zero inverse, a singular projection,
a $3×0$ polar factor and $X=(3/5,4i/5,0)^t$ against $T=|0⟩⟨0|$.
$XX^*$ and $T$ do not commute. The characteristic polynomial gives
$‖XX^*-T‖_1=8/5$, and the comparison realizes overlap $1/5$.

The [overview](../physics.md#48-can-one-encoder-satisfy-two-erasure-tests)
and [quantum role](../../.codex/agents/tdcsg_quantum.toml) preserve
the distinction from decoder guarantees. [Kondra et al., Lemma S4](https://arxiv.org/pdf/2608.01308#page=14)
and [Wilde, Lemma 4.3](https://arxiv.org/pdf/2611.32395#page=23) use
the same dimension ratio for pulled-back projectors.

## Stronger qutrit test (written argument)

For $K=3$ and three qubits each erased-reference marginal $D_A,D_B$ has
rank at most four in dimension six. Write $λ_A,λ_B$ for the smaller
target qubit eigenvalues and $p=1-\min(λ_A,λ_B)$. The two smallest
eigenvalues of $T_A$ are both $λ_A/3$. Hence the single-cut rank
bounds give $E≥4(λ_A+λ_B)/3≥8(1-p)/3$. Together with $E≥2p/3$
this gives $E≥8/15$.

For every projection $P$ on $AI$,
$\operatorname{tr}(P(T_A-D_A))≤e_A/2$. Indeed $T_A-D_A$ has trace
zero, so its positive eigenvalues sum to $e_A/2$. In an eigenbasis
each contributes with a weight in $[0,1]$. Equality forces weight one
on every positive eigenvector and zero on every negative one. Thus
$P$ commutes with the difference and the difference is nonpositive
on the orthogonal complement of the test.

Write $W_s(y)=(⟨s|⊗1_{BC})Vy$ for a qubit vector $s$ and logical $y$.
Expanding the maximally entangled input in its defining basis gives
$$
⟨s⊗\bar y|D_A|t⊗\bar w⟩=⟨W_t(w)|W_s(y)⟩/3.
$$
Choose unit top target eigenvectors $a,b$. Since
$\dim C=2$, choose a unit logical $x$ with $(⟨ab|⊗1_C)Vx=0$.
Let $r_A,r_B$ be the probabilities of $a^⊥,b^⊥$ on $Vx$.
Their sum is one plus the probability of joint failure, since the
probability of $ab$ is zero. In $AI$ take $v=a⊗\bar x$ and a unit
$z∈\ker D_A$ orthogonal to $v$, possible since the nullity is
at least two. On their span $T_A$ has mass at least
$((1-λ_A)+λ_A)/3$ and $D_A$ has mass
$(1-r_A)/3$. Thus $e_A≥2r_A/3$. Exchanging cuts gives $E≥2/3$.

Equality would require each projection to attain the entire positive
trace of $T_A-D_A$ or $T_B-D_B$. Thus $(T_A-D_A)v$ lies in
$\operatorname{span}(v,z)$. Since $T_Av=(1-λ_A)v/3$ and $D_Az=0$,
$D_Av=(1-r_A)v/3$. If $r_A<1$, then $v⊥\ker D_A$, leaving another
unit kernel vector perpendicular to $v,z$. Its expectation of $T_A-D_A$
is at least $λ_A/3$ and at most zero, forcing $λ_A=0$.
If $r_A=1$, then $r_B=e_B=0$, so $τ$ is pure by the rank bound.
By $D_B=T_B$ the probability outside $A⊗b⊗C$, averaged over
encoded basis vectors, vanishes. Each vector lies in this space. This leaves
at most two survivor columns for $D_A$ in the adapted basis. Its kernel
has dimension at least four, again forcing $λ_A=0$. Both targets are pure
by symmetry.

Now test $a⊗I$ and $b⊗I$. The two deficits sum to one third of the
sum of the two failure probabilities over an orthonormal logical basis
starting at $x$. Equality forces all failures on $x^⊥$ to vanish,
so $V(x^⊥)=a⊗b⊗C$ by equality of dimensions. Both tests attain
their upper bounds and commute with their targets, hence also with
their marginals. Since $r_A+r_B=1$, joint failure has probability
zero. Exchanging cuts if needed, take $r_A>0$ and a unit $a'⊥a$.
Then $W_{a'}(x)=b⊗u$ with $u≠0$. Choose $y∈x^⊥$ with $Vy=a⊗b⊗u$.
The entry of $D_A$ between $a'⊗\bar x$ and $a⊗\bar y$ is
$‖u‖^2/3>0$, contradicting commutation. Thus $E>2/3$. Compactness of
the isometries and target spaces and continuity of $E$ put the minimum
strictly above $2/3$. Its exact value remains open.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Physics
lake env sh -ec 'for f in TDCSG/Physics/JointTail*.lean; do lean "$f"; done'
lake env lean scripts/physics/JointTail.lean
```
