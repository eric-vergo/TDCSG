# Degree bounds from positive slice width relations

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $K$ be the field of real algebraic numbers. Suppose $R>0$ is
transcendental, $Y$ and $h_i$ are real with $h_i\in K$, and the distinct
heights $Y+h_i$ have positive half-widths $W_i$ satisfying
$$
 W_i^2=R^2-(Y+h_i)^2,\qquad
 \sum_{i=1}^m n_i W_i=C\in K,\qquad n_i\in\mathbb Z_{>0}.
$$
The relation has nonempty support, so $C>0$. Write $S=R^2$. Then $Y$ is
transcendental over $K$, and both extensions in
$$
 d=[K(R,Y):K(R)],\qquad e=[K(S,Y):K(Y)]
$$
are finite. They satisfy
$$
 d=2e\ge 2\bigl(\dim_K\operatorname{span}_K\{1,Y,W_1,\ldots,W_m\}-1\bigr).
$$
The full bound is a written proof. Lean proves the square root obstruction
below. For critical slice walks it also proves algebraicity if either the
height over the radius or the radius over the height has odd degree.
[Height over radius](../../TDCSG/CriticalRadius/OddHeight.lean) ·
[Radius over height](../../TDCSG/CriticalRadius/RadiusDegree.lean)

For an infinite switch walk on finitely many parallel slices at the critical
radius, use the positive width relation with the algebraic differences
of signed heights as the $h_i$. Combine coefficients on repeated heights
and keep the positive coefficients.
[Positive width relation](inward-velocities.md#positive-width-relation)

Under the hypotheses of the boundary-branch theorem, including order
seven, its marked relation uses at least four distinct heights since
the multiplicities are at most two and total at least eight. Any three
distinct half-widths are independent modulo $K$ under those hypotheses.
The argument below gives $d\ge8$ whenever the critical radius is
transcendental and these conditions on the marked widths hold.
[Boundary branches](boundary-branches.md#result) ·
[Independence of widths](bridge-recurrence.md#restrictions-on-other-width-relations)

## The polynomial of the relation

Put $F=K(S,Y)$. Every $W_i$ belongs to $F$. Adjoining them all gives a
finite Galois extension of $F$, since it is the splitting field of the
product of the square-root polynomials. Each automorphism can only change
signs of the $W_i$. Changing even one sign strictly decreases
$\sum_i n_i W_i$ in the given real embedding, so every automorphism fixes
all the widths.

Form the polynomial
$$
 P(s,y)=
 \prod_{\varepsilon\in\{-1,1\}^m}
 \left(\sum_i \varepsilon_i n_i\sqrt{s-(y+h_i)^2}-C\right).
$$
The product in formal radical variables is invariant under changing the
sign of each variable. It involves only their squares, yielding an
element of $K[s,y]$ with $P(S,Y)=0$.

For a sign vector $\varepsilon$, let $M_\varepsilon=\sum_i\varepsilon_i n_i$.
Write $N$ for the number of vectors with $M_\varepsilon\ne0$.
Give $s$ weight two and $y$ weight one, so the weight of $s^i y^j$ is
$2i+j$. Under $s=t^2u$, $y=tv$, for fixed complex $u,v$ with $u\ne v^2$
we can choose all radicals to have the same leading term
$t\sqrt{u-v^2}$ as $t$ tends to positive infinity. The factors with
$M_\varepsilon\ne0$ grow at most linearly, and those with
$M_\varepsilon=0$ are bounded. The coefficient of any power of $t$
above $N$ therefore vanishes for every such $u,v$ and is the zero
polynomial. Thus the weighted degree is at most $N$.

At $y=0$ the radicals can be taken as $\sqrt{t^2-h_i^2}=t+O(t^{-1})$
with $s=t^2$. Factors with $M_\varepsilon=0$ tend to $-C$ and the
others have leading terms $tM_\varepsilon$. At $s=0$ take the radicals
as $\mathrm i(y+h_i)$. Factors with $M_\varepsilon=0$ are the nonzero
constants $-C+\mathrm i\sum_i\varepsilon_i n_i h_i$, and the others
have leading terms $\mathrm i M_\varepsilon y$. Thus
$$
 N=\deg_y P=2\deg_s P=\deg_{\mathrm{wt}} P.
$$
All three degree functions are additive on products of nonzero
polynomials. For each factor the weighted degree bounds both $\deg_y$
and $2\deg_s$, so equality holds for each irreducible factor. An
irreducible factor $P_0$ with $P_0(S,Y)=0$ has weighted degree $D>0$ and
$$
 \deg_y P_0=D=2\deg_s P_0.
$$
The coefficients of $y^D$ and $s^{D/2}$ are nonzero constants, because
any extra power of the other variable would exceed weight $D$.

If $Y$ were algebraic over $K$, specializing at $Y$ would give a
polynomial in $s$ of positive degree with root $S$, making $S$
algebraic over $K(Y)$ and over $K$. Thus $Y$ is transcendental over $K$.
Irreducibility and Gauss's lemma give
$$
 [F:K(S)]=D,\qquad [F:K(Y)]=D/2.
$$

## The square root of the squared radius

### A single valuation for all the slice fields

For this construction allow any $R\ge0$ and write $A=K(\mathrm i)$ for
the complex algebraic numbers. For each real $Y$ consider the half-widths
$\sqrt{S-(Y+h)^2}$ with $h\in K$ and $(Y+h)^2\le S$. If a rational linear
combination of finitely many of them has a positive algebraic value,
include $Y$ and **every** one of these half-widths. Let $H_R$ be the field
they generate together with $S$ over $A$. Lean proves
$$
 R\in H_R \quad\Longleftrightarrow\quad R\text{ is algebraic over }\mathbb Q.
$$
The same field works for all infinite critical switch walks on finitely many
parallel slices at this radius. It also contains both coordinates of every
intersection of two distinct radius-$R$ circles with algebraic centres.
[Common field and membership criterion](../../TDCSG/CriticalRadius/CommonRadiusField.lean) ·
[Circle intersections](../../TDCSG/CriticalRadius/CommonCirclePoints.lean)

The algebraic case is immediate. Suppose $R$ is transcendental. Choose a
valuation subring $V$ of $\mathbb C$ containing $A$ with $S^{-1}\notin V$.
Such a ring exists by extending the place $S=0$ on $A[S]$. A valuation
subring contains at least one of $x,x^{-1}$ for each nonzero $x$. Its
nonunits form its maximal ideal $\mathfrak m$, and every nonzero element
of $A$ is a unit.

For one relation $\sum_i q_i W_i=C$ with $q_i\in\mathbb Q$ and
$C\in K_{>0}$, choose $e_i\in\{\mathrm i,-\mathrm i\}$ so that
$$
 f_i=W_i-e_i(Y+h_i)\in\mathfrak m,\qquad
 d_i=W_i+e_i(Y+h_i),\qquad f_i d_i=S.
$$
Indeed, if both inverses were in $V$, their product would be in $V$.
Set $b=\sum_i q_i e_i$ and $c=\sum_i q_i e_i h_i$. Then
$$
 C-bY-c=\sum_i q_i f_i\in\mathfrak m.
$$
Since $C$ is positive real and $c$ is purely imaginary, $C-c$ is a unit.
Hence $b\ne0$, so $Y\in V$ and each $W_i\in V$. If $d_k\in\mathfrak m$,
subtracting $f_k$ gives $Y+h_k\in\mathfrak m$. The nonzero constant
$C-\sum_i q_i e_i(h_i-h_k)$ would then lie in $\mathfrak m$. Thus
$d_i^{-1}\in V$ for every $i$.
[Choice of signs and units](../../TDCSG/ForMathlib/CirclePlace.lean#L137)

Take the $A$-algebra $B\subseteq V$ generated by $S,Y,W_i,d_i^{-1}$
for any finite collection of these relations. The ideal $(S)$ is proper
because $S^{-1}\notin V$. For each relation, $f_i=S d_i^{-1}$ gives
$W_i\equiv e_i(Y+h_i)$ modulo $(S)$. Hence $Y\equiv(C-c)/b$, and each
$W_i,d_i$ reduces to a constant. The image of $d_i$ remains invertible,
so $d_i^{-1}$ also reduces to a constant. Consequently $B/(S)=A$ and $S$
is prime in $B$. Since $B$ is a finitely generated algebra over a field,
it is Noetherian. The multiplicity of $S$ in any nonzero element is finite.
An equality $P^2=S Q^2$ with $P,Q\in B$ and $Q\ne0$ would equate an even
multiplicity with an odd one.

Extra translates can be included with coefficient zero. Finite collections
can be joined because the same $V$ works for every relation. Every field
expression uses only finitely many generators, so the obstruction holds in
$H_R$. In particular $R\notin F=K(S,Y)$.
[Square root exclusion](../../TDCSG/ForMathlib/CirclePrime.lean#L165) ·
[Common field of circle families](../../TDCSG/ForMathlib/CirclePrime.lean#L264) ·
[Individual slice fields](../../TDCSG/CriticalRadius/RadiusField.lean) ·
[Spin parameters over the common field](spin-family.md#one-quartic-extension-for-all-orders)

### A Laurent series proof for a single relation

To compute $[F(R):F]$, embed $F$ into the Laurent series field
$\mathbb C((s))$ with $S$ mapped to $s$.

At $s=0$ every root of $P(0,y)$, counted with multiplicity, is the
zero of a factor with $M_\varepsilon\ne0$. It has the form
$$
 y_0=\frac{C/\mathrm i-\sum_i\varepsilon_i n_i h_i}{M_\varepsilon}.
$$
In particular $y_0$ is nonreal and each $\mathrm i(y_0+h_i)$ is nonzero.
In the formal power series ring $\mathbb C[[s,y-y_0]]$, the $i$th
radical has a unique expansion with constant term $\mathrm i(y_0+h_i)$.
This follows recursively by squaring and dividing the coefficient
equations by twice that nonzero constant. At $s=0$ the expansion is
$\mathrm i(y+h_i)$.

Each sign factor that vanishes at $(0,y_0)$ has $y$ derivative
$\mathrm i M_\varepsilon\ne0$ there. It determines a unique series
$y_\varepsilon(s)$ with constant term $y_0$, by recursively solving the
coefficient equations of the sign factor. In the new formal coordinate
$Z=y-y_\varepsilon(s)$ the factor is $Z$ times a unit, since its
constant coefficient in $Z$ is zero and its $Z$ coefficient at $s=0$
is nonzero. All other factors at $(0,y_0)$ are units. For any coincident
series, its multiplicity in $P(s,y)$ over $\mathbb C((s))$ is therefore
the number of sign factors with that series. Summing over all $y_0$
gives $N$ roots counted with multiplicity, so $P$ splits over
$\mathbb C((s))$. In particular $P_0$ has a root there, inducing the
required embedding of $F$ by irreducibility over $K(s)$.

Every nonzero square in $\mathbb C((s))$ has even lowest exponent.
Since $s$ has lowest exponent one, $S$ is not a square in $F$.
Consequently $[F(R):F]=[K(R):K(S)]=2$. As $F(R)=K(R,Y)$, the tower law
gives $d=[F:K(S)]=D=2e$.

### Direction for formalization

A shorter route to $d=2e$ may use valuation rings throughout. For every
valuation ring $V$ of $K(R,Y)$ containing $K$ and $t\in V$, the target is
$tY\in V\iff tR\in V$. The [width estimate](../../TDCSG/ForMathlib/WidthValuation.lean#L59)
gives $tW_i\in V$ from $tY\in V$, so the circle equation gives $tR\in V$.

For the converse, if $tR\in V$ but $tY\notin V$, both $1/Y$ and $R/Y$
belong to $\mathfrak m$. Fix $k$ and set $Z=W_k/(Y+h_k)$. Then
$Z^2\equiv-1$ modulo $\mathfrak m$, and
$$
 \frac{W_i^2-Z^2(Y+h_i)^2}{Y}
 =\left(\frac{R}{Y+h_k}\right)^2
   \frac{(Y+h_k)^2-(Y+h_i)^2}{Y}\in\mathfrak m.
$$
Since $(W_i/Y)^2\in V$, we have $W_i/Y\in V$. The two linear factors in
the numerator, divided by $Y$, have residues that differ by $2Z$.
One is a unit, so
$W_i-\varepsilon_i Z(Y+h_i)\in\mathfrak m$ for some sign $\varepsilon_i$.
If $\sum_i\varepsilon_i n_i\ne0$ the sum has a pole. Otherwise the relation gives
$C^2+(\sum_i\varepsilon_i n_i h_i)^2=0$ in the residue field, impossible
since this is a positive constant in $K$.

The valuation criterion would give integrality of $R$ over $K[Y]$ and of
$R/Y$ over $K[1/Y]$, and likewise with $R,Y$ exchanged. For
$f=[K(R,Y):K(Y)]=2e$, scaling the monic minimal polynomial of $R$ by
$Y^{-f}$ after substituting $YX$ bounds the $Y$-degree of the coefficient
of $X^j$ in the original polynomial by $f-j$. This gives $d\le f$ and,
by symmetry, $f\le d$. This route remains to be formalized.

## Bounding the degree from below

The constant leading coefficient of $P_0$ in $s$ makes $S$ integral
over $K[Y]$. Each $W_i$ is integral over $K[Y]$ as well, by its
square equation. Also, along every complex branch for a given value
$y$ of $Y$, the values of $S$ are $O((1+|y|)^2)$ as $|y|\to\infty$.
Indeed the coefficient of $s^j$ in $P_0$ has degree at most $D-2j$.
Rescale $s$ by $(1+|y|)^2$ and divide the resulting polynomial by its
leading coefficient. The coefficients are then uniformly bounded,
as are all its roots by the monic polynomial root bound. Each width
on those branches is therefore $O(1+|y|)$ by its square equation.

Choose a $K$-basis $1,Y,w_1,\ldots,w_k$ of the span in the theorem,
taking the $w_i$ from the widths. We claim $1,w_1,\ldots,w_k$ are
independent over $K(Y)$. Otherwise, after clearing denominators, write
an alleged nontrivial relation as
$$
 p_0(Y)+\sum_{i=1}^k p_i(Y)w_i=0,\qquad p_i\in K[y].
$$
Choose $t\in K$ where some $p_i(t)$ is nonzero. Then
$g=p_0(t)+\sum_i p_i(t)w_i$ is divisible by $Y-t$ in
$K[Y,w_1,\ldots,w_k]$, by subtracting the relation. The quotient
$q=g/(Y-t)$ is therefore integral over $K[Y]$. Each conjugate of $q$
over $K(Y)$ comes from an embedding of $F$ over $K(Y)$. The growth
estimate for the widths therefore bounds all the conjugates of $q$
at large $|y|$. Its monic minimal polynomial has coefficients in
$K[Y]$ by integrality and the integral closedness of $K[Y]$ in
$K(Y)$. Those
coefficients, being elementary symmetric functions of the conjugates,
are bounded as $|y|\to\infty$ and hence constant. Thus $q$ is algebraic
over $K$. It is real, so it lies in $K$.

Now $g=q(Y-t)$ is a nontrivial $K$-linear relation among the chosen
basis vectors. If all $p_i(t)$ with $i\ge1$ vanish, then $p_0(t)\ne0$,
and the coefficients of $1$ and $Y$ still cannot both vanish. This
contradiction proves the claim. It gives $e\ge k+1$, which yields the
stated bound on $d$.

## The degree-eight lower bound

Suppose there are at least four marked widths and any three of them
are linearly independent modulo $K$. Then $d\ge8$.

The span of $1$ and any three widths has dimension four. Thus $e\ge3$,
and it suffices to rule out $e=3$. In that case the dimension bound
makes $1,W_1,W_2,W_3$ a basis of the span containing $Y$ and every
marked width. In particular $Y$ is an affine combination of the first
three widths, and for each $j\ge4$ there are $a_{ji}\in K$ with
$$
 W_j=a_{j0}+\sum_{i=1}^3 a_{ji}W_i .
$$
Each $a_{ji}$ with $1\le i\le3$ is nonzero, since omitting one width
would give a dependence among three widths modulo $K$.

### Patterns at infinity

Consider the complex conjugate values of the widths over a value $y$
of $Y$. Away from finitely many exceptional values, each comes from
a root of $P_0(s,y)$ by evaluating a rational expression in $S,Y$.
The preceding growth bound holds uniformly over these values.
The square equations also give
$$
 W_i^2-W_1^2=-2(h_i-h_1)y-(h_i^2-h_1^2)=O(1+|y|).
$$
Thus $|W_i|\le |W_1|+O(\sqrt{|y|})$ as $|y|\to\infty$.
The affine expression for $Y$ in the first three widths implies a
lower bound $|W_1|\ge c_0|y|$ for a constant $c_0>0$ and all
sufficiently large $|y|$. Factoring $(W_i/W_1)^2-1$ gives
$$
 W_i=\varepsilon_i W_1+O(1),\qquad \varepsilon_i\in\{-1,1\}.
$$
Indeed at least one of $|W_i/W_1-1|$ and $|W_i/W_1+1|$ is at least
one, so the smaller is $O(1/|y|)$.

Call a sign pattern for the first three widths a pattern at infinity
if it occurs at conjugate values for unbounded $|y|$. View it up to
simultaneously reversing all three signs. There are four possible
patterns. At least three occur. If at most two did, a nonzero
$K$-linear form on the three widths could vanish on every pattern at
infinity. The corresponding combination of widths would then be
bounded on all branches at infinity and integral over $K[Y]$. The
bounded-conjugate argument above would make it constant in $K$,
contrary to independence modulo $K$.

On every occurring pattern $(\varepsilon_1,\varepsilon_2,\varepsilon_3)$,
the leading term of $W_j$ gives
$(\sum_{i=1}^3 a_{ji}\varepsilon_i)^2=1$. If all four patterns occurred,
normalize $\varepsilon_1=1$. Comparing the four squared expressions,
the coefficients of $\varepsilon_2$, $\varepsilon_3$ and
$\varepsilon_2\varepsilon_3$ would all vanish. These are the three
pairwise products of the $a_{ji}$ multiplied by two. Hence exactly
three patterns occur.

Temporarily reverse signs on the first three widths so the absent
pattern is $(+,+,+)$ up to simultaneous reversal. Represent the three
remaining patterns as $(-,+,+)$, $(+,-,+)$ and $(+,+,-)$. Their row
matrix is invertible, and it sends each of the eight vectors
$$
 \pm(1,0,0),\quad\pm(0,1,0),\quad\pm(0,0,1),\quad\pm(1,1,1)
$$
to a different vector in $\{-1,1\}^3$. These are therefore all possible
coefficient vectors of a further width in the sign-adjusted basis.
The six vectors with zero coordinates have already been excluded.
There can be at most one further width, since two with coefficient
vectors $\pm(1,1,1)$ would be dependent modulo $K$.

There are consequently exactly four widths. Revert the temporary sign
choices. The three coefficients of $W_4$ in the original basis have
absolute value one. The positive relation expresses the same
coefficients as $-n_i/n_4$, so all four coefficients $n_i$ in the
relation are equal and
$$
 T=W_1+W_2+W_3+W_4\in K_{>0}.
$$
The leading terms of the four widths must sum to zero. Thus each
pattern has two positive and two negative signs. All three such
patterns up to simultaneous reversal occur, since their restrictions
to the first three widths include three distinct patterns.

### The four-width identities

Translate the height coordinate so that $\sum_i h_i=0$, replacing $Y$
by $Y+\frac14\sum_i h_i$ and each offset by its deviation from the mean.
Write $A,B,D$ for the signed sums of the widths with respective sign
vectors $(+,+,-,-)$, $(+,-,+,-)$ and $(+,-,-,+)$. Let $a,b,c$ be the
same signed sums of the offsets. Expanding the square equations gives
$$
 TA+BD=-4aY-bc,\qquad
 TB+AD=-4bY-ac,\qquad
 TD+AB=-4cY-ab.
$$
For instance, $TA+BD=2(W_1^2+W_2^2-W_3^2-W_4^2)$ and
$2(h_1^2+h_2^2-h_3^2-h_4^2)=bc$ since the offsets sum to zero.

On the first sign pattern, $A$ grows unboundedly and $B,D$ are
bounded. On the other two patterns, $B$ and $D$ respectively grow
unboundedly with the remaining two bounded. The three identities
force $a,b,c$ to be nonzero. Their squares are pairwise distinct
because any equality would make two of the offsets equal. For example,
$a+b=2(h_1-h_4)$ and $a-b=2(h_2-h_3)$.

The identities also show that
$Y+TA/(4a)+TB/(4b)+TD/(4c)$ is bounded on all branches at infinity.
This element is integral over $K[Y]$, so it equals a constant
$\delta\in K$. Substituting the resulting expression for $Y$ into
the identities gives
$$
 BD=\frac{Ta}{b}B+\frac{Ta}{c}D-4a\delta-bc
$$
and the two cyclic versions. Along a sequence with $A$ unbounded,
divide the latter two equations by $A$ to get $D\to Tb/a$ and
$B\to Tc/a$. Taking the limit in the displayed equation gives
$$
 4abc\delta
 =T^2\left(c^2+b^2-\frac{b^2c^2}{a^2}\right)-b^2c^2.
$$
Along a sequence with $B$ unbounded, the same calculation gives the
formula with $a$ and $b$ interchanged. Subtract and divide by
$b^2-a^2$ to obtain
$$
 \frac{1}{T^2}=\frac{1}{c^2}-\frac{1}{a^2}-\frac{1}{b^2}.
$$
Summing all three cyclic identities gives
$3/T^2=-(1/a^2+1/b^2+1/c^2)$, which is impossible for real nonzero
$T,a,b,c$. Hence $e\ge4$ and $d\ge8$.
