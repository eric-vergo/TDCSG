# Binary congruences for roots of unity and zero

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**An integral half of a sum of three digits is itself a digit.**
Here a digit means zero or a complex root of unity. The orders may
differ. This gives a sharp bound on a weighted sum of differences
at positions two through four of two character rows with opposite
parities. A congruence from the reversed rows forces a modulus of
at least $3/4$. Cancellation by the forward tail would require less
than $1/2$.

The [digit lemmas](../../TDCSG/Continuation/DigitNorm.lean) and the
[sharp local estimate](../../TDCSG/Continuation/DigitNormMixed.lean)
are proved in Lean in `TDCSG.Continuation.DigitNorm`. The application
to periodic rows below explains the input to those proofs. The
four-digit extension at the end is a written argument.

## Divisibility and sign

Write $k\mid t$ when $t/k$ is integral over $\mathbb Z$, for a positive
integer $k$. Every digit is an algebraic integer. In a common number
field every complex embedding maps digits to digits. In particular
each image has modulus at most one. A nonzero algebraic integer has
some image of modulus at least one, since the product of all its
images, counted by embedding, is a nonzero rational integer.
In Lean we adjoin the two
digits to $\mathbb Q$ and use `NumberField.exists_conjugate_one_le_norm`.

**Two digits.** If $k\mid a-b$ with $k\ge3$, then $a=b$.
Every image of the quotient has modulus at most $2/k<1$.
If $2\mid a-b$, both $(a-b)/2$ and $(a+b)/2$ are integral,
as they differ by $b$. Their product is $(a^2-b^2)/4$.
The first result applied to the squared digits gives $a^2=b^2$.
Thus distinct digits equal modulo two are antipodes of modulus one.
The pair $1,-1$ shows that the threshold three is sharp.

**Three digits.** For digits $u,a,b$,
$$
 2\mid u+a+b
 \quad\Longleftrightarrow\quad
 u+\epsilon a+\delta b=0
 \quad\text{for some }\epsilon,\delta\in\{1,-1\}.
$$
For $u=0$ use the two-digit result. Otherwise $u^{-1}$ is also a
digit and division by $u$ reduces to $u=1$. If the all-positive
sum is even, so are all four signed sums. Their product is
$$
 \prod_{\epsilon,\delta=\pm1}(1+\epsilon a+\delta b)
 = 1-2(a^2+b^2)+(a^2-b^2)^2.
$$
It is divisible by $16$, yet every image has modulus at most
$1+4+4=9$. The product must vanish. Conversely, if a signed sum
vanishes, $(u+a+b)/2$ equals one of $0,u,a,b$. This also proves
the assertion about integral halves. It applies after any change
of signs.

The mean square of the conjugate moduli is the Cassels height
studied by [McKee, Oh and Smyth](https://arxiv.org/abs/2007.00270).
The product here only needs one image of a nonzero integral
quotient to have modulus at least one.
[Lam and Leung](https://arxiv.org/abs/math/9511209) determine the
possible lengths of vanishing sums at a fixed order. The criterion
above tests whether *given* entries admit a vanishing choice of signs.

## A sharp local estimate

Take four digits $a,b,c,d$ and put
$$
 S=a+b,\quad D=a-b,\quad Q=a^2+b^2,\qquad
 P=D+\frac{c-d}{2}+\frac{a^2-b^2}{4}.
$$
**Theorem.** If $8\mid 1+S+2(c+d)+4Q$, then $|P|\ge3/4$.
For $(-1,0,1,1)$ the numerator is $8$ and $P=-3/4$.

**Proof.** Put $u=(1+S)/2$ and $T=4P=D(4+S)+2(c-d)$.
The hypothesis gives $4\mid u+c+d+2Q$. Thus $u$ is integral
and $2\mid u+c+d$. By the three-digit criterion, either
$S=\pm1$ or $D=\pm1$, and $u$ is a digit. Two further digits are
$$
 z=\frac{u+c-d}{2},\qquad w=\frac{u-c+d}{2}=u-z.
$$
Interchanging $(a,c)$ with $(b,d)$ negates $T$ and preserves the
hypothesis.

* **If $S=-1$**, then $|D|\ge1$. This follows from $D=2a-S$
  when $a\ne0$ and directly when $a=0$. Now $u=0$, so $c=\pm d$.
  If $c=-d$, the congruence gives $2\mid Q$. As
  $Q/2=D/2+a^2$ in this case, we obtain $2\mid D$, forcing
  $a=b$ or $a=-b$. The former contradicts $|D|\ge1$ and the
  latter contradicts $S=-1$. Thus $c=d$ and $|T|=3|D|\ge3$.
* **If $S=1$**, interchange rows if necessary to make $a\ne0$.
  Then $u=1$ and $T=10a-3-4w$, so $|T|\ge10-3-4=3$.
* **Otherwise**, interchange rows to make $D=1$. Now $u=a\ne0$,
  since $a=0$ would force $S=-1$. We have $T=3+4z$. At $z=0$
  this has modulus three. Otherwise $1,z,a$ have modulus one,
  and $|1-a|=|b|\le1$, $|z-a|=|w|\le1$. Each of $1,z$ has
  projection at least $1/2$ onto $a$, by expanding the squared
  distance. Hence $|T|\ge\Re(T\bar a)\ge7/2$.

In every case $|4P|\ge3$. The equality example establishes sharpness
for this local hypothesis. It does not assert that the four digits
extend to a pair of character rows with a common value.

## Where the congruence comes from

For a common period $L\ge5$ write $s_j=x_j+y_j$ and $d_j=x_j-y_j$.
The map to local data is $(x,y)\mapsto(x_2,y_2,x_3,y_3)$.
Suppose $x_1=y_1=1$, $x_4=x_2^2$, $y_4=y_2^2$, and both rows
vanish at $L$. For opposite signs under reflection,
$d_{L-j}=\pm s_j$ with a fixed sign for $1\le j<L$.
If the binary block $\sum_{j=1}^L 2^{-j}d_j$ vanishes, reversal
and division by four give
$$
 0=1+s_2+2s_3+4s_4+\sum_{j=5}^L2^{j-2}s_j.
$$
The terms from five on are divisible by eight. The forward equation
multiplied by four gives $|P|\le2\sum_{j=5}^L2^{2-j}<1/2$,
contradicting the theorem. This comparison uses only finite sums.
The discarded positions still matter for the congruence. A small
forward reading by itself does not imply any divisibility.

For a reduced rational $r/k$ with $0<r<k$ and $k\ge3$, arbitrary
periodic digit rows separate at this argument. Clear denominators
through the last nonzero difference $d_m$ of a common block.
Then $k\mid r^m d_m$, so Bézout gives $k\mid d_m$, impossible.
For binary weights the periodic blocks $(1,-1)$ and $(0,1)$ both
give $1/4$ before repetition. The missing character hypotheses
matter. These are ordinary generating values, with no claim about
equality of Dirichlet series at a single argument. The local bound
also gives no uniform noise tolerance for recovering a full row.

## A further sign test

For **four** digits an even sum still has a vanishing signing.
Here is a written proof. Fix the first sign and vary the other
three independently. In each embedding the average squared modulus
of these eight sums is the sum of the squared moduli of the digits,
at most four. Their product has modulus at most $2^8$ by the
arithmetic and geometric mean inequality. Equality would require
four unit digits with all eight squared moduli equal. Averaging
those squares against each product of two distinct signs gives
twice the real inner product of the corresponding pair of digits.
Thus equality would make the four vectors pairwise orthogonal in
the real plane, which is impossible. Dividing the product by
$2^8$ now gives an algebraic integer of modulus strictly below one
in every embedding. One signing must vanish.

The half-sum assertion stops at three digits, as four copies of
one give a half-sum of two. At five digits the same mean-square
bound no longer suffices. A next test is to reduce short lists of
roots modulo two in the full cyclotomic integer ring and check
each even list for an exact vanishing signing. Reducing at just
one prime above two can admit spurious lists.
For example, with $\zeta$ a primitive seventh root,
$1+\zeta+\zeta^3$ vanishes modulo the prime
$(2,1+\zeta+\zeta^3)$ of $\mathbb Z[\zeta]$. Indeed
$\Phi_7=(X^3+X+1)(X^3+X^2+1)$ modulo two and the first cubic
has no root in $\mathbb F_2$. Modulo the full ideal $(2)$ this
degree-three polynomial is nonzero. No signing vanishes.
