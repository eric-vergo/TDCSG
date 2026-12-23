# Independent review of mixture weights and route flags

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Both Lean results pass.** I rebuilt the targets, elaborated all ten source
files and tested the public imports before reading the guides. The public
theorems and the review script use at most `propext`, `Classical.choice`
and `Quot.sound`.

## Three calibrated gaps

[MixtureRecovery.readings_iff](../../TDCSG/Physics/MixtureRecovery.lean)
uses product minus cyclic at order 49, with common rational weights and
a positive replica count. Only the first candidate must have nonzero
product. The answer includes multiplicity up to permutation. At
$(1,1,-2)$ I obtained $(0,-790272,38723328)$ with five replicas.
Negating the weights reverses the column sign. The triples $(0,1,2)$
and $(0,3,4)$ both give three zeros. I also checked a surjection adding
three copies of one column edge. With all weights one its gap is
$42\cdot6\cdot49^3=29647548$.

For the [degree-17 argument](physics-mixture-recovery.md), let $p$ be
the product and $E$ the sum of squares of the weights. Five occurrences
per colour leave two factors. Averaging over colour
permutations leaves either $E/3$ or $-E/6$ at zero total, in addition
to the common product $p^5$. Thus single repeats retain just $p^5E$.
The real scaling example uses $108864/192=567$. A finite search found
304,192 distinct values of $2[ab(a+b)]^5(a^2+ab+b^2)$ modulo rational
seventeenth powers for coprime $1\le a\le b\le1000$. I stripped powers
$2^{17},3^{17},5^{17}$ repeatedly. The two factors $ab(a+b)$ and
$a^2+ab+b^2$ are coprime,
and no prime at least seven can occur four times in $ab(a+b)$ or
seventeen times in $a^2+ab+b^2$ in this range. Rational collisions at
unrestricted height remain open.

## Exact recovery

For the [closed 27 rows](physics-single-swap.md), the counts
$(m,s_0,s_1)$ are $(8,5,1)$ with the swap and $(8,5,2)$ without it.
[OrbitFlagsReview.nonorthogonal](../../scripts/reviews/OrbitFlagsReview.lean)
gives maxima nine and ten for all normalized pure flags with nonzero
overlap and both routes present. The route amplitudes are normalized.
`split_obstruction` checks a maximum of one against a count of two
when only the joint record identifies each row.

For two basis flags, `orthogonal` proves maximum ten on the swapped
table. The receiver conditionally undoes the last swap. Two pruning
rounds give the upper bound even with several encoder branches. The
[general orthogonal argument](physics-orbit-attainment.md) is sound.
The permutation $K_0(x)\mapsto K_0(R'Rx)$ is well defined by receiver
injectivity and bijective on that image. The general case remains written.

## Error at dimension ten

**Written result.** Fix the swapped 27-row table, $K=10$, normalized
amplitudes and unit pure flags. Let
$p_r=|a_r|^2>0$, $p_*=\min_r p_r$ and $h=|\langle v_0,v_1\rangle|$.
For isometric encoding and a complete joint decoder, the infimum of
entanglement infidelity on the maximally mixed logical input satisfies
$$
p_* h^2/64000\ \le\ \inf\delta\ \le\ p_* h^2.
$$

Write $B_{rb}=F_{rb}A$ for the unweighted loss branch after encoding.
Stack the decoded blocks $T_{rbj}=D_j(v_r\otimes B_{rb})$ as $X_{rb}$.
Write $C_{rb}$ for the stack replacing each block $T$ by
$(\operatorname{tr}T/K)I$. Trace preservation gives
$$
\delta=1-K^{-2}\sum_{r,b,j}p_r|\operatorname{tr} T_{rbj}|^2
=K^{-1}\sum_{r,b}p_r\|X_{rb}-C_{rb}\|_F^2.
$$
The norm here is Frobenius. Each $X$ is a contraction by decoder
completeness and split injectivity. Each $C$ is also a contraction since
$\|C\|_{\rm op}^2=\|C\|_F^2/K\le\|X\|_F^2/K\le1$. For $i=(r,b),j=(s,b)$,
$X_i^*X_j=\langle v_r,v_s\rangle B_i^*B_j$ and $C_i^*C_j$ is scalar.
Subtract the latter and expand as $(X_i-C_i)^*X_j+C_i^*(X_j-C_j)$.
Writing $M^0=M-(\operatorname{tr}M/K)I$, orthogonal projection gives
$$
h\,g(A)\le 2\sqrt{K\delta/p_*},\qquad
g(A)=\max_{r,s,b}\|(B_{rb}^*B_{sb})^0\|_F.
$$

This continuous function has a positive minimum on the compact set of
isometries by [card_le_orbitBound_of_scalar](../../TDCSG/Physics/OrbitAttainmentGram.lean).
Indeed $g=0$ would imply $10\le9$.
In fact $g(A)\ge1/40$. For label one, the two branches together count
every row outside the nine-row $00$ cell at least once. Their squared
norms sum to at least one since $AA^*\le I$. By the parallelogram law
one of $B_{01}\pm B_{11}$ has squared norm at least one. Its rank is
at most nine. On a unit kernel vector its centered Gram has norm at
least $1/10$, while expansion bounds its Frobenius norm by $4g(A)$.

For the upper bound project onto the more probable route's flag and
guess that route on a hit, the other on a miss. Run the basis-flag
decoder with the guess. Each correctly identified route is exact
individually since its infidelity is nonnegative and the weighted sum
vanishes. A wrong guess has probability $p_*h^2$ and costs at most one.

The same order holds for the worst trace distance with a reference,
using half the trace norm. Testing the maximally entangled input against
its original ray gives distance at least $\delta$. For the guessing
decoder, every input is unchanged except on the wrong guess.

The [full crop replay](../../scripts/physics/SingleSwap.lean) confirmed two
changed rows, both split tests, both mass certificates and the pruning
histories $1069,223,47,27,27$ and $1069,187,9,0,0$. Conditional on those
finite checks, the same quadratic order holds with an unspecified
positive lower constant. If $g=0$, each fibre of at most nine surviving
rows has scalar Gram of rank below ten, hence vanishes on the encoder.
Split injectivity then removes its rows. Three rounds reduce to the
closed table, contradicting $g>0$ there. Compactness applies on the
full input. The tested global swap supplies the upper construction.

I typechecked the comparison in scratch Lean and proved the stacked
Gram identity, signed rank bound and centered-Gram obstruction there.
The norm estimates are written proofs. The next test is whether a
joint measurement can improve the leading coefficient over the best
strategy that guesses the route first.

## Replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.OrbitAttainment TDCSG.Physics.MixtureRecovery \
  TDCSG.Physics.SingleSwapExamples TDCSG.Physics.CrossCellRecovery \
  TDCSG.Physics.LossCirculationData TDCSG.Walls.MarkerAnnuli
lake env lean scripts/physics/MixtureRecovery.lean
lake env lean scripts/physics/OrbitAttainment.lean
lake env lean scripts/reviews/OrbitFlagsReview.lean
lake env lean --run scripts/physics/SingleSwap.lean
~~~
