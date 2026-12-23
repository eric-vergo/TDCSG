# The repeated-weight rational fibre

Eric Vergo and OpenAI GPT-6.2 Sol

For zero-total rational weights the calibrated graph gaps through
degree seventeen depend on the product to the fifth power times
the squared norm. The reference triple $(1,1,-2)$ has invariant
$-192$. A distinct unordered triple on this level would tie every
graph of degree at most seventeen. The degree-eighteen joint
repetition would separate it. Lean gives an exact equivalence between
such a tie and two primitive integer systems. The published first and
second parts of Darmon and Merel's Main Theorem exclude both systems.
Lean proves the reduction and the conditional graph conclusion.
[Graph gap theorem](../../TDCSG/Physics/SingleRepeatGraph.lean) ·
[Darmon and Merel](https://perso.imj-prg.fr/loic-merel/wp-content/uploads/merel-pub/winding.pdf#page=1) ·
[Lean recovery](../../TDCSG/Physics/RepeatFibre.lean)

## The two primitive systems

An equal invariant is nonzero, so the weights have nonzero product.
Up to a colour permutation they are a rational scale times
$(a,b,-a-b)$ with positive coprime integers $a,b$. Put
$P=ab(a+b)$ and $Q=a^2+ab+b^2$. The scale equation is
$P^5Q=96u^{17}$ for a nonzero rational $u$. Coprimality of $P,Q$,
oddness of $Q$, and $v_3(Q)\le 1$ give exactly
$$
(P,Q)=(2A^{17},3B^{17})\quad\text{or}\quad(P,Q)=(4374A^{17},B^{17}).
$$
The reverse direction uses $u=A^5B$ or $u=9A^5B$, respectively.
The three pairwise coprime factors $a,b,a+b$ each extract a
seventeenth power with their assigned coefficient. The only way to
split the coefficient $4374=2\cdot3^7$ across different factors would
put $2$ on one and $3^7$ on another. In a suitable signed order this
would give
$$
2X^{17}+2187Y^{17}=Z^{17},\qquad
(2X^{17})^2+(2X^{17})(2187Y^{17})+(2187Y^{17})^2=B^{17}.
$$
Modulo $103$, the power residues are $0,1,56,102,46,57,47$.
The two equations admit only the joint zero choice for the first
two powers, which contradicts coprimality. The computation allows
either residue to vanish individually.
[Prime exponent reduction](../../TDCSG/Physics/RepeatFibreArithmetic.lean) ·
[Modulo $103$](../../TDCSG/Physics/RepeatFibreModular.lean)

After placing the weighted factor on the right, the systems are
$$
X^{17}+Y^{17}=MZ^{17},\qquad
X^{34}+X^{17}Y^{17}+Y^{34}=CB^{17},
\qquad (M,C)\in\{(2,3),(4374,1)\}.
$$
Here $X,Y,Z$ are nonzero signed integers, $B$ is positive, and
$\gcd(|X|,|Y|)=1$. The first system requires $X\ne Y$ for a
genuine tie. Its diagonal gives the reference direction. In the
second system the norm equation itself excludes $X=Y$. In the
reverse direction, divide the signed triple
$(X^{17},Y^{17},-MZ^{17})$ by $k(XYZ)^5B$, with $k=1$ or $9$,
respectively. It then has invariant $-192$. The two pure powers
are odd by the first equation and coprimality. The weighted term
is even. The weights are therefore distinct. The equivalence includes
the actual tensor gaps through \(17\).
[Signed systems](../../TDCSG/Physics/RepeatFibreSystems.lean) ·
[Exact converse and graph equivalence](../../TDCSG/Physics/RepeatFibre.lean)

## Global exclusion and local controls

The first system already gives a primitive nontrivial
seventeenth-power progression. In the second, subtract the norm
equation from the square of the sum to obtain
$$
(XY)^{17}+B^{17}=(4374Z^{17})^2.
$$
A prime dividing $XY$ and $B$ divides both $X$ and $Y$ by the
norm equation. The nonzero square root is a multiple of $4374$,
so the product of the three new entries is outside $\{0,1,-1\}$.
These are precisely the primitivity and nontriviality checks for
Darmon and Merel. Thus $(1,1,-2)$ is the only unordered rational
triple on the level by the published results. Every different
unordered zero-total rational triple separates from it at degree
seventeen. Permutations of the reference have the same graph gaps.
In Lean, `ProgressionTheorem` and `SquareTheorem` state the two
exponent-seventeen inputs as hypotheses and
`separates_reference_iff` proves the conditional graph cost.
[Darmon and Merel, Main Theorem](https://perso.imj-prg.fr/loic-merel/wp-content/uploads/merel-pub/winding.pdf#page=2) ·
[Lean reductions and cost](../../TDCSG/Physics/RepeatFibre.lean)

For a prime $p$, let $S$ be the set of seventeenth powers in
$\mathbb F_p$, including zero. Normalize by a nonzero pure power.
The residue $r$ of the other pure power divided by it satisfies
$r\in S$, $r+1\in M S$ and $r^2+r+1\in C S$. At $103$ the
filtered sets are $\{1\}$ and $\{-1\}$. Swapping the pure powers
when the proposed denominator vanishes reduces that case to
$r=0$, absent from both sets. Hence $103$ divides $X^{17}-Y^{17}$
in the first system and $Z$ in the second. Scratch Lean decisions on
the same finite sets gave the same singleton results at
$239,307,409,919,953,1123$. The combined divisibility modulus is
$3040079756140921831$. The library certifies the implications at
$103$. The first system's diagonal and the second system's zero-base
point survive these finite tests.
[Certified local controls](../../TDCSG/Physics/RepeatFibreModular.lean)

The replay checks the reference direction, the first-system diagonal,
the second-system zero-base point, the degree-seventeen separation
from $(1,2,-3)$, and vanishing gaps through seventeen for the
missing-colour triple $(1,0,-1)$. The earlier curve replay also
checks a square discriminant with a cubic that does not split.
[Replay](../../scripts/physics/RepeatFibre.lean) ·
[Curve contrast](../../scripts/physics/SingleRepeat.lean)

```sh
export GIT_ALLOW_PROTOCOL=file
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.RepeatFibre
lake env lean -DwarningAsError=true scripts/physics/RepeatFibre.lean
```
