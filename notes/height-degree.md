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
The bound below is a written proof. A real embedding and inward
persistence prove algebraicity for odd $d$ in Lean.
[Odd-degree criterion](../TDCSG/CriticalRadius/OddHeight.lean)

For a finite parallel-slice walk at the critical radius, use the
positive width relation with the algebraic differences of signed
heights as the $h_i$. Combine coefficients on repeated heights and
keep the positive coefficients.
[Positive width relation](inward-velocities.md#positive-width-relation)

Under the hypotheses of the boundary-branch theorem, including order
seven, its marked relation uses at least four distinct heights since
the multiplicities are at most two and total at least eight. Any three
distinct half-widths are independent modulo $K$ under those hypotheses.
The span of $1$ and three marked half-widths therefore has dimension
four, giving $d\ge6$ when the critical radius is transcendental.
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
