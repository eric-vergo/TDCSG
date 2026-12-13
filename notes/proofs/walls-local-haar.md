# Why invariant mass is proportional to area

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $D$ for the union of the two closed disks of radius $r$ centred at
$\pm1$, and $\lambda$ for planar area. At every
$r\ge S=2\sqrt{4-\sqrt5}$, [the fivefold theorem](../../TDCSG/Walls/LocalHaarFive.lean)
gives
$$
\mu=\frac{\mu(\mathbb C)}{\lambda(D)}\,\lambda|_D
$$
for every finite Borel measure $\mu$ invariant under the two disk turns
and carried by $D$. In particular, an invariant probability on $D$ must
be normalized area. The argument includes $r=S$.

The [translation result](../../TDCSG/Walls/MeasureTransport.lean) supplies
the dynamical input. There is a dense set $T$ of vectors such that
$\mu(A+t)=\mu(A)$ whenever $t\in T$, $A$ is Borel and both $A$ and
$A+t$ lie in $D$. This is a statement about whole Borel sets. Density
of individual orbits alone would give no such equality.

## Extending the allowed translations

Take any open $U\subseteq D$. Fix $t\in\mathbb C$ and a Borel set $A$
with $A,A+t\subseteq U$. Choose a compact $K\subseteq A$ and an open
$V\supseteq A+t$. The set $K+t$ lies in the open set $U\cap V$.
By compactness of $K$ and continuity of addition, there is a neighbourhood
of $t$ in which every $s$ satisfies $K+s\subseteq U\cap V$. Choose
$s\in T$ in that neighbourhood. Then
$$
\mu(K)=\mu(K+s)\le\mu(V).
$$
Take the supremum over $K$ and the infimum over $V$. Regularity of finite
Borel measures on the plane gives $\mu(A)\le\mu(A+t)$. Applying the same
inequality to $A+t$ and $-t$ gives equality.

## Comparing two sets by translation

For Borel $A,B\subseteq U$, translation by $t$ sends
$A\cap(B-t)$ onto $B\cap(A+t)$. Both sets lie in $U$, so their masses
are equal for every $t$. Integrating gives
$$
\begin{aligned}
\mu(A)\lambda(B)
 &=\int_{\mathbb C}\mu(A\cap(B-t))\,d\lambda(t)\\
 &=\int_{\mathbb C}\mu(B\cap(A+t))\,d\lambda(t)\\
 &=\mu(B)\lambda(A).
\end{aligned}
$$
For the first equality, each $x\in A$ contributes for exactly the vectors
$t\in B-x$, a set of area $\lambda(B)$. Tonelli's theorem allows us to
count these pairs in either order. The last equality follows by replacing
$t$ by $-t$ and exchanging $A,B$. The [Lean proof](../../TDCSG/Walls/LocalHaar.lean)
uses the measure-preserving map $(x,t)\mapsto(x,x+t)$ on
$\mu\times\lambda$. No connectedness or boundedness of $U$ is needed.

## Ruling out boundary mass

Now let $U$ be the union of the open disks. The set $D\setminus U$ is
compact and contained in two circles, so it has area zero. It remains to
show that $\mu$ gives it zero mass too.

For each $x\in D\setminus U$, density gives $t\in T$ with $x+t\in U$.
The relative neighbourhood
$$
E=(D\setminus U)\cap(U-t)
$$
of $x$ has a translate $E+t\subseteq U$ of area zero. The comparison
above with $A=E+t$ and $B=U$ gives $\mu(E+t)=0$, since $\lambda(U)>0$.
The original translation property on $D$ gives $\mu(E)=0$. Finitely many
such neighbourhoods cover $D\setminus U$, proving the claim.

Since $\mu(D^c)=0$, this yields $\mu(U)=\mu(\mathbb C)$. Also
$\lambda(U)=\lambda(D)$ is positive and finite. Comparing $A\cap U$
with $U$ for arbitrary Borel $A$ proves the formula. The
[compact-region argument](../../TDCSG/Walls/LocalHaarBoundary.lean)
applies to any compact region containing a nonempty open set of full area.
