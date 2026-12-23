# One independently moved register on the six-site orbit

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

On the two adjacent squares, **six ordered registers are necessary
and sufficient for a qubit** if one unknown register may receive an
independent lifted word. The same threshold holds for two flagged
erasures followed by a common lifted word on the survivors. The encoder
uses just three of the six sites. Its protection extends to all common
monomial unitaries and any single local channel in the unflagged model.

| Model on the six sites | Exact result |
| --- | --- |
| One common word, no loss, lengths 1, 2, 3 | Maximum dimensions 1, 1, 3 |
| One flagged loss, then a common word, lengths 2, 3, 4 | Maximum dimensions 1, 1, 3 |
| Two flagged losses or one independently moved slot | First qubit at length 6 |
| Independent words everywhere | Maximum dimension 1 at every length |

[Lean entry point](../../TDCSG/Walls/MatchingCode.lean) ·
[Exact computations](../../scripts/walls/MatchingCode.lean) ·
[Square geometry](smoothing-fourier-orbit.md) ·
[Actual lifted action](smoothing-square-lift.md) ·
[Independent review](referee-report-fourier-matching.md)

## Channel and proof scope

Each slot has one orthogonal basis ket per site, on a single
moving-frame spin line. Slot order is preserved. There is one copy
of the encoded state, arbitrary complex isometric subspace encoding,
no extra side information and deterministic recovery with zero error.
In the flagged model the decoder receives just the two lost positions
and the remaining ordered registers. In the other model it receives
all registers and no fault location. The group and encoder are known,
the common word and local fault are unknown. No positional uncertainty
or heralded success is assumed.

Write $V$ for the encoding and $E_j$ for the allowed error operators,
including individual lost-symbol branches at a fixed flag. The
Knill–Laflamme test is
$$
 V^*E_i^*E_j V = M_{ij} I
$$
for every pair, including different words and different erased symbols.
For necessity, dilate the common recovery to an isometry. For each pure
logical input the sum of the corrected branch states is its rank-one
projector. Positivity confines each summand to that same line,
including when some branches vanish. Each branch of the dilation
therefore factors into the logical ket and an environment vector.
Linearity on sums of two basis kets forces the same vector for every
logical ket in that branch. Taking inner products gives the test.
For sufficiency choose a finite basis of the error span and diagonalize
its positive Gram matrix $M$. The normalized nonzero combinations
give isometries with orthogonal images. Undo these isometries coherently
and discard the index. This works for every linear combination and for
any trace-preserving channel with Kraus operators in the span.

Lean checks the normalized six-register amplitudes, the full two-site
matrix test with arbitrary output embeddings, the flagged tests with
phases and all pairs of unflagged local faults. It proves the five-slot
vanishing theorem from collective monomial tests, including the step
from separating diagonal phases to the projected sectors. At the tuned
orders three and four, `SquareLift.five_zero` applies those scalar tests
to the actual smooth forward action with either sign at each center.
The reduction between the two noise models, the short-length capacity
arguments and the decoder construction are written proofs. Lean also
checks the three-slot collision criterion. The exact script checks the
numerical ranks and the Fourier counterexample independently of the
symbolic proofs.
[Lift review](referee-report-square-lift.md)

## What the square supplies

Use the [two-harmonic Fourier twists](smoothing-fourier-orbit.md) about
$0,1$ on $\{-1/2,1/2,3/2\}\times\{-1/2,1/2\}$. For order $n=3,4$ let
$c=\log(1+2\sqrt3/3)$, let $b_n$ be the positive log odds for level
$n/4$, and take $h=2/(c+b_n)$, $R^2=1/2+hb_n$. At the two squared
radii $1/2,5/2$ the signed angles in revolutions are respectively
$\pm1/4,0$. The actual radial twists and these signed turns are checked
by [the square chart](../../TDCSG/Smoothing/FourierOrbit.lean).
Use the continuous half-angle lift, multiplying the moving ket by
$\zeta^{\pm1}$, $\zeta=e^{\pi i/4}$, and a fixed ket by one. Both
choices of each generator sign give the same lifted action.
`SquareLift.action_eq_table` proves this for literal forward words.
Seven repetitions implement the inverse because the restriction has
order eight on position and phase.

With the chart's one-based labels the positive permutations are
$A=(1\,2\,3\,4)$ and $B=(2\,1\,5\,6)$. Products act right to left.
On $\mathbf P^1(\mathbf F_5)$ assign the labels $1,2,4,3,0,\infty$
in order. These permutations are $2x$ and $2-2/x$. The stabilizer
of site two contains $T=AB=(1\,5\,6\,3\,4)$ and
$H=A^2BA^{-2}=(4\,3\,5\,6)$. Since $HTH^{-1}=T^2$, the twenty
products $T^iH^j$ with $0\le i<5$, $0\le j<4$ are distinct.
Transitivity gives order at least 120. The ambient fractional linear
group has order $(25-1)(25-5)/4=120$, and only the identity fixes
three distinct points. Thus every ordered triple of distinct sites
can be sent to every other.

Here is a short check that all opposite quarter phases are available.
In eighth-root exponents $A^4$ gives fours on a four-set. Conjugating
and subtracting gives fours on every pair. For the indicated lifted
words $HT$ and $T^2H$ the input exponents are $(2,2,2,1,4,1)$ and
$(2,4,2,3,4,5)$. Following the first by the inverse of the second
therefore gives $(0,-2,0,-2,0,-4)$ and identity permutation.
Adding fours on sites four and six produces the desired opposite
pair on sites two and four. Conjugate to any ordered pair.
These pairs generate all vectors of even exponents with sum zero
modulo eight. Conversely the graph of the two squares is bipartite,
so a path returning to its site has even exponent. Each generator is
odd and contributes total exponent four modulo eight, forcing zero
total for identity permutations. This gives the kernel of size
$4^5$ and group order $120\cdot4^5$. The
[exact lift enumeration](../../scripts/smoothing/FourierOrbit.lean) checks
both sizes, the kernel congruences and the two composite words.

For $k\le3$, two occupancies $u,v$ have the same diagonal character
only if $u_j-v_j$ is constant modulo four. Since $6c=0\bmod 4$ the
constant is even. The case two requires total absolute difference at
least twelve, exceeding $2k$. The case zero gives equality. To isolate
one occupancy, for each other occupancy multiply by a diagonal character
operator minus its value on that other occupancy. This kills every
competitor and leaves a nonzero multiple of the desired projector.
The error span is closed under products because the words form a group.
[Triple separation](../../TDCSG/Walls/MatchingCodeSeparation.lean) ·
[Filtering and scalar compression](../../TDCSG/Walls/MatchingCodeBridge.lean)

## Short lengths and the two noise models

An occupied projector of rank $r$ with scalar compression restricts to
a nonzero scaled isometry on the code. Hence the dimension is at most
$r$. At one slot every occupancy has rank one. At two, the two possible
arrangements of unequal letters are interchanged by a lifted name swap
after removing its common phase. The two eigenprojections have rank
one and lie in the error span. At three slots an occupancy with a
repeated symbol has rank at most three. On three distinct letters
a lifted transposition fixing the third acts as three disjoint swaps
times a common phase. Both eigenprojections have rank three. This
proves the bounds even for superpositions across occupancies.

For the qutrit use the position of the unique $b$ in $(a,a,b)$,
$a\ne b$. A common monomial maps these kets to the same positions
with the same phase and a different ordered pair of labels. Two output
strings coincide exactly when position and ordered pair both coincide.
Extract the position coherently and discard just the ordered pair.
With one flagged erasure, fix the position and any occupied lost letter.
Its branch is a scaled isometry satisfying the survivor test. The
three preceding bounds apply. At four slots the
[balanced binary code](walls-collective-phase.md) attains three.

At one site the group span contains every matrix unit by occupancy
projection followed by transitivity. Independent words on all slots
therefore span all matrices and force dimension one. With just one
fault, take two errors with common words $U,V$ and distinct faulty
positions $p,q$. The relative operator is $U^*V$ on all other slots
and has factors $X^*V,U^*Y$ at $p,q$ for independent local words
$X,Y$. These ratios vary independently of $U^*V$. Their span gives
arbitrary matrices on the pair, exactly the tests from two lost-symbol
branches and common survivor motion. Coincident fault positions are
included by choosing any second position and leaving its factor
$U^*V$. Thus the two models have the same correction criterion for
length at least two. This argument needs full local span only in
passing from the restricted word faults to all two-site matrices.

## Five slots force every amplitude to vanish

Suppose a code contains a qubit and restrict to two orthonormal
columns. For each string write its two complex entries as a row
$F$. Fix two erased symbols and both positions. Apply the occupancy
filters to the three survivors. On a constant triple the projector
has rank one, so all strings containing a triple repeat have zero row.
On distinct symbols each permutation of the three names acts on the
six arrangements up to a common phase. The symmetric and alternating
projectors are rank one. Both annihilate the columns, so in each
orientation separately the three rows obtained by cycling the
distinct letters sum to zero. The test for the identity minus a
name swap will also be used below.
[Projected tests](../../TDCSG/Walls/MatchingCodeFive.lean)

**Four distinct letters.** Suppress a fixed fifth slot and write a
string for its row. For distinct $a,b,c,d$ the two sums
$$
 (abcd+cbda+dbac)+(abcd+acdb+adbc),\qquad
 (adbc+dbac+badc)+(acdb+cbda+badc)
$$
are each zero by the cyclic equations. Subtraction gives
$abcd=badc$. With five distinct letters the resulting double swaps
identify $abcde$ with $baced$ and then with both $bcade$ and $cabde$.
With one repeated letter the chain
$abcdd=badcd=abddc=bacdd$ interchanges two of the singletons.
It applies to any pair of singletons and again identifies both cyclic
rotations of the first three letters. The cyclic sum forces zero.
[Pattern exhaustion](../../TDCSG/Walls/MatchingCodeObstruction.lean)

**Two pairs and one singleton.** Let $a,b$ occur twice, $c$ once.
Fix an $a$ at $i$. Among the other four positions put the second
$a$ at $j$ and $c$ at $m$. Write the resulting row as $x_{jm}$,
and let $g_{ij}=\sum_{m\ne i,j}x_{jm}$. For any oriented triangle
among those four positions,
$$
 x_{jm}+x_{kj}+x_{mk}=0.
$$
Subtract its reverse. The antisymmetric half of the array is
$u_j-u_m$ for potentials of sum zero, by taking differences from
one base vertex and centering. Adding both orientations shows every
triangle of the symmetric half has zero edge sum. Each edge occurs
twice, so the total edge sum is zero. Subtracting the opposite
triangle gives zero row sums for this half. Thus $g_{ij}=4u_j$,
$\sum_{j\ne i}g_{ij}=0$ and
$$
 x_{jm}-x_{mj}=(g_{ij}-g_{im})/2.
$$

Erase $a$ at $i$ and $b$ at $j$. On distinct survivors subtract the
swap of names $a,c$ from the identity. Pairing its six entries gives
the sum of three Gram matrices of the differences just computed.
Writing $g_r=g_{ir}$, $S=\sum_{r\ne i}g_r^*g_r$, the scalar form is
$$
 D_j=\frac14\!\!\sum_{\substack{r<s\\r,s\ne i,j}}
 (g_r-g_s)^*(g_r-g_s)=\frac34 S-g_j^*g_j.
$$
Indeed the three remaining rows sum to $-g_j$. Summing the four tests
gives $2S$, so each $g_j^*g_j$ is scalar and has rank at most one.
It vanishes. Hence $x_{jm}=x_{mj}$, which allows exchanging the
singleton with either $a$ for fixed $b$ positions. These three rows
are equal and their sum vanishes by the same result for $g$ with
$a,b$ exchanged. This eliminates the final pattern.
[Variance identity](../../TDCSG/Walls/MatchingCodeVariance.lean)

In the unflagged model any shorter code could be padded with fixed
ancillas to length five. Discard the added outputs and recover on
the original registers, including the no-fault case if only an
ancilla was faulty. For two flagged losses apply the equivalence
of the tests at the original length first, then pad in the unflagged
model. Two losses require at least two registers.

## Six slots and three input colors

Split the registers into left and right triples, indexed by
$\mathbf F_3$. For a permutation $\sigma$ let $|\sigma\rangle$
be the uniform normalized sum over all six bijective assignments
of three fixed colors to the left, copying the color at $i$ into
right slot $\sigma(i)$. Each basis string determines its matching,
so these six states are orthonormal. Set $\rho(i)=i+1$,
$\tau(i)=1-i$, and $\omega=(-1+i\sqrt3)/2$. Encode
$$
 |0_L\rangle=\frac1{\sqrt3}\sum_{k=0}^2|\rho^k\rangle,\qquad
 |1_L\rangle=\frac1{\sqrt3}\sum_{k=0}^2\omega^k|\tau\rho^k\rangle .
$$
The [Lean representation](../../TDCSG/Walls/MatchingCodeBasic.lean)
uses the two affine color assignments $i\mapsto u\pm i$ as coordinates.
The code matrix entries divide the raw overlap by 18, accounting for
both column normalizations.

First compare strings agreeing outside the lost pair. Within one
triple the affected arrangements are identical or differ by a swap.
For identical arrangements, summing over the other triple gives
three terms of modulus one squared for either logical column and
zero cross terms. For a swap only cross terms can contribute. At
fixed sign of the intact triple, its three offsets run once through
the odd matching indices, hence their sum is zero. With one loss
on each side the other two entries of each row determine the
entire arrangement. Only diagonal physical entries contribute.
Reversing the left row around its lost position preserves the
lost letters and interchanges logical parities. Equal diagonal
sums and vanishing coherences follow.
[Ordinary two-site test](../../TDCSG/Walls/MatchingCodeOrdinary.lean)

For arbitrary common monomials on the two sides of an overlap,
align common output labels by a partial bijection of input colors.
Complete it to a permutation of the three colors. Renaming both
rows of one string leaves its matching and phase index unchanged.
After alignment a survivor collision requires ordinary agreement
and agreement of the two output label maps on each visible color.
The latter condition depends only on the erased pair, since a
color is absent exactly when both erased positions contain it.
The product of phases on the survivors is the product on all
six slots divided by the two lost factors, also determined by
the erased pair. Absorb both conditions in the arbitrary two-site
matrix. This gives the full test even for distinct lost branches.
The [alignment lemma](../../TDCSG/Walls/MatchingCodeMotion.lean)
allows arbitrary output sets. The
[fault theorem](../../TDCSG/Walls/MatchingCodeFault.lean) expands
the pure tensor inner product for arbitrary local maps into a finite
output alphabet. The two exceptional factors supply the two-site
matrix. The other four supply the common survivor overlap.

## The decoder for an unflagged fault

Common motion carries the code to the same encoding $V_S$ on the
unordered image triple $S$, up to one common phase. Factor the local
error after that motion. All twenty image triples occur on the square,
and local words span all matrix units. The exact error span on the
code is therefore generated by 2160 maps
$$
 E_{S,p,a,b}=|b\rangle\langle a|_p V_S,\qquad
 |S|=3,\quad 1\le p\le6,\quad a\in S,\quad 1\le b\le6 .
$$
Sort them by output counts. Unequal count blocks are orthogonal.
Within a block the scalar Gram entries can be calculated on logical
zero, a uniform positive sum.

| Counts | Blocks | Maps per block | Positive eigenvalues with multiplicities | Total rank |
| --- | ---: | ---: | --- | ---: |
| $2,2,2$ | 20 | 18 | $2$ once, $1/2$ eight times | 180 |
| $3,2,1$ | 120 | 6 | $1/3$ six times | 720 |
| $2,2,1,1$ | 90 | 12 | $2/3$ twice, $1/3$ eight times | 900 |

1. Unchanged counts give the nine position and color indicators on
   each side. Their within-side Gram is $I/3+(J-I)\otimes(J-I)/6$
   with $J$ the three by three all-ones matrix. Between sides every
   entry is $1/9$, since each pair of opposite slots is matched
   with probability $1/3$ in either logical parity. The combined
   constant direction has eigenvalue two. The four dimensions of
   zero row and column sums on each side have eigenvalue $1/2$.
   The remaining directions are null.
2. An internal substitution determines $S,a,b$ from the counts.
   Different substitution positions could collide only by swapping
   unequal symbols. This changes parity within one side or destroys
   the permutation condition across sides. The Gram is $I_6/3$.
3. For an external change the doubletons and singletons determine
   two source triples. Within either source the new color identifies
   its position. Between sources the two singleton positions must
   lie on opposite sides. Their relabeling preserves the matching,
   and the overlap is $1/9$ for each opposite pair. Grouping by
   source and side gives two copies of
   $\left(\begin{smallmatrix}I/3&J/9\\J/9&I/3\end{smallmatrix}\right)$.
   Use equal and opposite constants and the two constant-orthogonal
   planes in each copy.

Choose an orthonormal eigenbasis in the indicated positive spaces.
For each such vector $u$ with eigenvalue $\lambda$, form
$D_u=\lambda^{-1/2}\sum_j u_j E_j$. Then
$D_u^*D_v=\delta_{uv}I$. Send $D_u|i\rangle$ to
$|i\rangle\otimes|u\rangle$ and discard the second factor. In
particular $D_u|i\rangle\langle j|D_v^*$ maps to
$\delta_{uv}|i\rangle\langle j|$, including $i\ne j$. A physical
channel on this span has Kraus maps $\sum_u c_{ku}D_u$ with
$\sum_{ku}|c_{ku}|^2=1$, so every matrix unit is recovered exactly.
Tensoring with reference matrix units proves preservation of entanglement
with any finite reference. The same identity extends to trace-class
states on arbitrary untouched references by trace-norm approximation.

The reachable span has dimension 3600. The corrupted first column
alone spans 1800 dimensions, so any isometric recovery on this span
with exact logical output needs a syndrome factor of dimension at
least 1800. The construction attains it. Extend to a channel on the
whole physical space by projecting onto this span and returning a
fixed state on the complementary outcome. The minimal syndrome count
on the span does not bound the environment of such an extension.
For full monomial motion on $d\ge3$ sites the identical block count
gives $45\binom d3+60\binom d4$ syndrome directions.

## Where the construction fails

Take the three-color Fourier transform $F_{ab}=\omega^{ab}/\sqrt3$
on the input colors and the identity elsewhere. In one triple its
compression to distinct arrangements has entries
$\omega^2/(3\sqrt3)$ for equal parities and $\omega/(3\sqrt3)$
otherwise. Indeed an arrangement is affine of slope $\pm1$ and the
dot product modulo three is twice the product of the slopes. On
uniform even and odd states $e,o$ the compression is
$\left(\begin{smallmatrix}\omega^2&\omega\\\omega&\omega^2\end{smallmatrix}\right)/\sqrt3$.
It kills both zero-sum subspaces. The first codeword is
$(e\otimes e+o\otimes o)/\sqrt2$. The second has zero sum in each
left parity for any right arrangement. Hence
$$
 V^*F^{\otimes6}V=\operatorname{diag}(-1/3,0).
$$
Even the identity and this single common basis change violate exact
correction for this encoder. Along any analytic unitary path joining
them the diagonal difference is analytic and nonzero at the endpoint,
so violations occur arbitrarily close to identity. This leaves other
encoders and approximate correction open.

## Reproduction

Build the entry point and run the executable checks from the checkout.

~~~sh
lake build TDCSG.Walls.MatchingCode
lake env lean scripts/walls/MatchingCode.lean
~~~

The script uses rational elimination for the cyclic constraints on
the patterns $(2,2,1),(2,1,1,1),(1,1,1,1,1)$, with nullities
$5,0,0$. It checks all $15\cdot6\cdot81=7290$ erasure tests and
the Fourier compression in $\mathbf Z[\omega]$ after clearing
denominators. It constructs the 2160 maps from their output strings,
checks both logical diagonals and both coherences within all 230
blocks, and computes ranks and eigenvalue multiplicities over the
rationals. The executable checks supplement the kernel proofs.
The script also prints the axiom dependencies of the main theorems.
