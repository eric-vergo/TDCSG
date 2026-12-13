# A quantum memory from two six-bit records

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

**One logical qubit can survive the loss of any one known site in six.**
A second construction on a ring of $12m$ qubits, $m\ge 1$, survives any
known contiguous burst of at most $2m+1$ erasures. This guarantee is sharp.
At length $2m+2$ the lost part can distinguish the logical basis states
with nonzero advantage. The burst bound concerns a single interval.
It gives no such guarantee for the same number of scattered losses.

The construction takes the local indistinguishability idea from
[Li and Boyle, §§III–IV](https://arxiv.org/pdf/2311.13040) and uses the
[Knill–Laflamme conditions](https://arxiv.org/abs/quant-ph/9604034).
The proof below builds the recovery operation directly. All theorem names
are in `TDCSG.Physics.Code`. The unequal Fibonacci block extension below is
a separate paper argument.

## What the dynamics supplies

For the rotation $x\mapsto\{x+s\}$ with $s=(\sqrt5-1)/2$, record
$\lfloor x+s\rfloor$ before each step. The first six bits are

| Starting coordinate | Record | Weight |
| --- | --- | --- |
| $1/10$ | `010110` | 3 |
| $1/5$ | `011010` | 3 |

The entries follow by taking differences of $\lfloor x+ks\rfloor$
for $0\le k\le6$, using $0.618<s<0.619$. A zero sends the phase to at
least $s>1/2$, so a second consecutive zero is impossible. Yet both
records begin and end with zero. Closing the memory into a ring puts
these two zeros next to one another. The shift operation below permutes
**memory registers**. It need not produce another valid return record.
The dynamics supplies the two classical seeds. Preparing coherent
amplitudes, inflating blocks and doubling a period are coding operations.

## Why coherent averaging matters

A raw record split at the erasure has state $|e\rangle|r\rangle$,
with $e$ lost and $r$ retained. For two such states, tracing out $e$
multiplies their outer product on the surviving registers by
$\langle e'|e\rangle$. At a differing erased site this factor is zero.
The plus and minus superpositions therefore become identical after loss.
See `raw_coherence_zero` in [CodePatch](../../TDCSG/Physics/CodePatch.lean).

Instead, for two length-$n$ words $w_b$, prepare

$$
V|b\rangle=\frac1{\sqrt n}\sum_{i=0}^{n-1}|T^i w_b\rangle,
\qquad (T^i w_b)_j=w_b(i+j\bmod n).
$$

The [necklace hypotheses](../../TDCSG/Physics/CodeBasic.lean) require
all $2n$ shifted words to be distinct and the two weights to agree.
Both hold for the records above by `six_necklace`. Removing one bit
leaves its value determined by the common weight minus the surviving
weight. Thus the retained string still identifies the whole row $(b,i)$.
Over all shifts the number of ones at any fixed position equals the
weight, independently of $b$.

[Code](../../TDCSG/Physics/Code.lean) proves `Necklace.cyclic_orthonormal`
and `Necklace.correctable`. The identity `encode_eq_cyclic` ensures one
fixed encoder works for every erasure position. Write $V_e x$ for the
surviving amplitudes with the erased register fixed at $e$.
For these six-bit seeds, `six_knill_laflamme` gives

$$
\langle V_e x,V_d y\rangle=\tfrac12\delta_{ed}\langle x,y\rangle.
$$

The erased qubit has density $I/2$ on every unit input, and the reduced
cross term between distinct logical basis states vanishes.
The theorem `six_recover` restores every entry of $|x\rangle\langle y|$.

## A decoder for arbitrary finite patches

In [CodePatch](../../TDCSG/Physics/CodePatch.lean), the logical alphabet
$L$ and the nonempty sample set $I$ are finite. Each row $(b,i)$ has a lost
pattern $E(b,i)$ and retained pattern $R(b,i)$. The encoder assigns it
amplitude $x_b/\sqrt{|I|}$. The two hypotheses of `Patch.Correctable` are

1. $R$ is injective on all rows.
2. For every $e$, the number of $i$ with $E(b,i)=e$ is independent of $b$.

Fix a reference symbol $a$. Match samples separately in each fiber of
$E$ to get permutations $\sigma_b$ satisfying
$E(b,\sigma_b i)=E(a,i)$. The surviving basis can now be relabelled by

$$
U|R(b,\sigma_b i)\rangle=|b\rangle|i\rangle.
$$

Injectivity makes this an isometry on the span of the retained rows.
For every $e$, the new amplitudes are
$(UV_e x)_{b,i}=x_b A_{e,i}$ with
$A_{e,i}=\mathbf1_{E(a,i)=e}/\sqrt{|I|}$. This proves the factorization
for arbitrary complex inputs, including their relative phases.
Taking overlaps gives
$\langle V_e x,V_d y\rangle=\langle x,y\rangle\langle A_e,A_d\rangle$.
Summing the diagonal over $e$ returns $\langle x,y\rangle$.

After erasure the available matrix is
$\rho=\sum_e |V_e x\rangle\langle V_e y|$. Apply $U$ and trace out $i$.
The result at $(b,c)$ is
$x_b\overline{y_c}\sum_{e,i}|A_{e,i}|^2=x_b\overline{y_c}$.
This covers mixed states by linearity. The Lean statements are
`unpack_isometry`, `unpack_encode`, `knill_laflamme`, `encode_isometry`
and `recover` in `Patch.Correctable`. The decoder is specified on the
support reached by erasure. A channel on all inputs can additionally
send the orthogonal complement to a fixed state. That extension and
a gate implementation are outside the Lean result.

## A sharp growing burst bound

[CodeScale](../../TDCSG/Physics/CodeScale.lean) repeats each bit $m$
times, then duplicates the resulting period. For each logical symbol,
superpose the $6m$ shifts of one period with amplitude $1/\sqrt{6m}$.
Every physical position has a block index modulo 12 and a fine offset
in $\{0,\ldots,m-1\}$. The full interval from $(j,t)$ to $(j+2,t)$
contains $m-t$ sites, a whole block, and $t+1$ sites, hence $2m+1$
sites. `Scale.arc_card` and `Scale.arc_burst` cover all starts.
`Scale.Burst` allows any subset of this interval.

**Equal local counts.** Both cyclic seeds have exactly the triples
`001`, `010`, `011`, `100`, `101`, `110`, once each. Fix the fine shift.
A window of $2m+1$ sites meets at most three consecutive shifted blocks.
Matching their triples permutes the six coarse shifts and preserves
every bit in the window simultaneously. This gives `Scale.Burst.matching`.

**Unique complement.** The erased sites occupy at most three consecutive
physical blocks. For each block modulo six, at least one of its two
copies survives intact. Reading offset zero in these copies identifies
the seed and coarse shift. At any other offset we can tell whether
the shift carried into the next block, since consecutive rotations are
distinct. The list of carries determines the fine shift. This proves
`Scale.Burst.unique`. The resulting theorem `Scale.Burst.recover` uses
the same encoder at every position by `Scale.table_encode`.

**Failure one site later.** Erase the last bit of block zero, all of
blocks one and two, and the first bit of block three. Consider the
outcome $0\,1^m0^m\,1$. Its first two bits differ, forcing fine shift
zero. The coarse pattern must be `0101`, which occurs once in the
first seed and never in the second. [CodeLimit](../../TDCSG/Physics/CodeLimit.lean)
proves `Scale.longer_card` and the exact diagonal test
`Scale.longer_leaks`. The probabilities are $1/(6m)$ and zero. By
necessity of the Knill–Laflamme conditions this interval cannot be
corrected exactly.

## Sharp threshold for unequal Fibonacci blocks (written proof)

Let $h(1)=10$, $h(0)=1$, as in
[Li and Boyle, §IV](https://arxiv.org/pdf/2311.13040#page=5).
After $k$ inflations let $A=|h^k(0)|$, $B=|h^k(1)|$. These lengths
start at $(1,1)$ and evolve by $(A,B)\mapsto(B,A+B)$. The two inflated
seeds each have period length $N=3(A+B)$. Double the period and
superpose its $N$ shifts with equal amplitude as before.

**Claim.** The first uncorrectable full interval has length
$2(A+B)$ on $6(A+B)$ sites. Thus the exact guaranteed fraction tends
to $1/3$. The first leaking lengths are $4,6,10,16,26,42$.

**Keeping the row.** Every cyclic image parses uniquely. Pair each zero
with its preceding one and read each unpaired one as a singleton.
A rotation preserving the image preserves this partition, inducing
a rotation of the parent. Since both seeds are primitive, induction
shows every such rotation fixes every block and is trivial. Likewise,
equivalence of the images would descend to equivalence of the seeds.
The complement of an interval of length at most $N$ contains a full
period and therefore determines both the seed and shift.

**Counting what is lost.** For a finite string $v$, let $D_k(v)$ be
the difference of its occurrence counts in the two periodic strings
at level $k$, counting one start per residue modulo $N$. Allow strings
longer than one period. Single-bit counts agree because the two seeds
have equal weights. Two-bit counts also agree. At level zero this
follows by inspection. At positive levels there is no `00`, so each
zero accounts for one `01` and one `10`, determining the remaining
count as well.

Give zeros and ones arbitrary positive costs $x,y$. Minimize the
**interior** cost of $u$ over all witnesses $D_k(aub)\ne0$ with
endpoint bits $a,b$. Write $L_k(x,y)$ for this minimum. Witnesses
exist since a full period distinguishes the seeds, and bounded cost
allows only finitely many interiors. For a minimizing $u$, the matrix
$(D_k(aub))_{a,b}$ has every row and column sum zero. Indeed dropping
one endpoint gives exactly the corresponding marginal, whose interior
is strictly cheaper, or gives a two-bit string. Thus **all four**
entries are nonzero, alternating in sign.

At level zero the seeds are reversals. A palindrome $u$ would make
this matrix antisymmetric under transpose, impossible because its
diagonal is nonzero. A minimizing $u$ must therefore contain both bits.
The witness `0101` has interior `10`, giving $L_0(x,y)=x+y$.

At positive levels a minimizing interior begins and ends with one,
since otherwise one possible endpoint would force `00`. Every one
starts a block. Between the first and last one the unique parsing
therefore gives $u=h(v)1$, allowing empty $v$. For every $v$,
$$
D_{k+1}(a\,h(v)1\,b)=D_k((1-a)\,v\,(1-b)).
$$
Indeed the symbol immediately before the initial block is the final
symbol of the preceding block, the complement of its parent bit.
The symbol following the terminal one is zero for a parent one and
one for a parent zero. Each occurrence corresponds bijectively to a
parent occurrence by these block starts, including across the seam.
Consequently minimizing at level $k+1$ reduces to a parent minimum,
and a parent witness gives the matching upper bound. We obtain
$$
L_{k+1}(x,y)=y+L_k(y,x+y).
$$
Equivalently $L_k(x,y)+x+y$ equals twice the sum of the two coordinates
after $k$ iterations of $(x,y)\mapsto(y,x+y)$. Setting $x=y=1$ and
restoring the two endpoints proves the claimed first unequal length.

Below this length the erased histograms agree and the patch decoder
applies. At equality, a differing count gives differing probabilities
on the lost registers because the retained rows are distinct. This
violates the necessary erasure condition. The construction concerns
finite rings. Inflation and coherent shifts are additional operations
on memory registers.

## Beyond the exact threshold

For equal blocks the [approximate recovery calculation](physics-approx.md)
gives the optimal diamond error $2a/(3m)$ for a full burst of $2m+1+a$
sites with $0\le a\le m$.

**An optimal histogram decoder (written).** For any uniform binary patch
with injective retained rows, let $P_b(e)$ be the erased histogram
normalized to mass one. For each nonempty fiber take the normalized
uniform sum $|v_{b,e}\rangle$ of its retained rows. These vectors are
orthonormal, so relabel them isometrically by $|b\rangle|e\rangle$.
Discard the second label. Indeed the encoded basis vector decomposes as
$\sum_e\sqrt{P_b(e)}|v_{b,e}\rangle|e\rangle_{\rm lost}$ with zero
terms omitted. The output keeps the diagonal and scales the coherence by
$$
F=\sum_e\sqrt{P_0(e)P_1(e)}.
$$
The induced phase flip has probability $(1-F)/2$. Before recovery
the difference of the erased plus and minus states is a direct sum
on the paired vectors $v_{0,e},v_{1,e}$ with eigenvalues
$\pm\sqrt{P_0(e)P_1(e)}$ and zeros elsewhere. Its trace norm is $2F$,
so the [same contraction argument](physics-approx.md) proves optimal
diamond error $1-F$. This evaluates any doubled Fibonacci interval up
to a period from its two histograms.

## The whole Fibonacci error curve through one period (written proof)

Put $S=A+B$, so the period is $N=3S$. Erase $\ell=2S-1+d$ consecutive
sites with $0\le d\le S+1$. The minimum diamond error is
$$
\boxed{\displaystyle
\frac{2\min(d,S)+\min(d,A)+\min(d,B)}{3S}.}
$$
In particular the first leaking interval costs $4/N$. At length $N-1$
all coherence is lost. Below $2S-1$ the error is zero by the threshold
proof above.

**Matching runs.** Compare two periodic words at every pair of starting
residues, advancing both indices together. A maximal run is a string of
matches with a mismatch immediately before and after it. Include empty
runs between consecutive mismatches. For a word compared with itself,
exclude the identical alignment. Primitivity and inequivalence ensure
every remaining alignment has mismatches.

After one inflation the nonempty maximal runs correspond bijectively
to the parent runs, with
$$
v\longmapsto h(v)1.
$$
Indeed a maximal match must begin and end in one, as a matched zero
would also match its predecessor and successor. The initial ones mark
block starts on both sides, and parsing up to the terminal ones recovers
the same parent substring on both sides. The mismatches flanking the
run correspond to unequal parent letters by the endpoint rule above.
Conversely those parent mismatches force exactly these two ends.
The starting block boundaries recover both parent residues uniquely.
For self-comparisons distinct starts remain distinct in both directions.

After $k$ steps a run with $a$ zeros and $b$ ones at level zero has length
$$
aA+bB+S-2.
$$
The extra terminal ones contribute $\sum_{j=0}^{k-1}|h^j(1)|=S-2$
by telescoping the length recurrence. Any run descending from an empty
run at a later level is therefore at most $S-2$ long.

The table lists all level-zero runs of length at least two. The entries
are the two starting residues, numbered from zero. To reproduce it, scan
the pairs with unequal preceding bits and equal next two bits, then
extend to the first mismatch.

| Comparison | Starts | Run |
| --- | --- | --- |
| First seed against itself | $(0,2),(2,0)$ | 01 |
| First seed against itself | $(1,4),(4,1)$ | 10 |
| First against second | $(0,3)$ | 010 |
| First against second | $(1,2)$ | 101 |
| First against second | $(2,0)$ | 0110 |
| First against second | $(4,4)$ | 1001 |

The second seed is the reversal of the first, so its self-comparison
has the same run lengths and letter counts. Runs of at most one bit
at level zero yield length at most $B+S-2$. Thus self-matches have
length at most $2S-2$, and every lost pattern of length $\ell$ occurs
at most once per seed. Each common pattern contributes exactly $1/N$
to $F$.

The four long runs between seeds have lengths $2S+A-2$, $2S+B-2$,
$3S-2$, $3S-2$. A run of length $r$ supplies $\max(0,r-\ell+1)$
matching pairs of starts, including any windows wrapping at the seam.
Each pair belongs to exactly one run. Summing gives
$$
NF=(A-d)_++(B-d)_++2(S-d)_+,\qquad u_+=\max(0,u).
$$
Subtracting from $N$ and dividing by $N$ gives the claimed error.
The argument uses injectivity on the retained period. Longer erasures
need a separate check of that hypothesis.
