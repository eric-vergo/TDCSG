# Sharp radius for bounded Penrose edge words

Fix a side of the Penrose model set. For an integer label \(a\), write \(P(a)\)
for its physical projection and \(I(a)\) for its internal coordinate. An edge
\(a\to a+e_i\) is present when both physical vertices lie on the fixed side.
There exist \(c,d\in\mathbb C\) with \(d\ne0\) and a uniform length bound
for disk words taking \(c+dI(a)\) to \(c+dI(a+e_i)\) on every edge if and
only if
\[
r>R=\operatorname{criticalRadius}(5).
\]
The bound is uniform across the graph. Each edge may choose its own word from
all words within that bound.

## The compact walk

Let \(\zeta=e^{2\pi i/5}\), \(\varphi=(1+\sqrt 5)/2\) and
\(\tau=\varphi-1\). Thus
\(I(e_0)=1\), \(I(e_2)=\zeta^4\), \(I(e_3)=\zeta\) and
\(I(e_2)+I(e_3)=\tau\). For a small positive real number \(b\), take the
compact set
\[
K_b=([-1,1]+ib)\;\cup\;([0,1]-\zeta^4+ib).
\]
For \(0\le t\le1\),
\[
|t-\zeta^4|^2=t^2-\tau t+1\le 2-\tau<7/5.
\]
If \(b<1/100\), both segments lie within the closed internal disk of radius
\(6/5\). Given any finite exceptional set, only finitely many values of
\(b\) put either segment through an exceptional point.

Starting at \(ib\), use \(+e_0\) when the current internal position is
\(t+ib\) with \(t\le0\), reaching \(t+1+ib\). For \(t>0\), use \(-e_2\)
then \(-e_3\) to reach \(t-\tau+ib\), via the second segment. In both cases
the next real phase lies in \([-1,1]\). Each completed move increases the
real physical projection by \(1\) or \(\varphi\), respectively. Since
physical and internal projections have equal kernels on integer labels,
all completed moves reach distinct internal positions.

Suppose a fixed radius \(s\) realizes all positive basis steps whose
endpoints are in \(K_b\), under the encoding \(x\mapsto c+dx\). Membership
in the same disk orbit is symmetric and transitive. The negative steps
are therefore available as well, and the orbit of \(c+dib\) is infinite.

## The threshold

A bounded set of edge word lengths gives a finite set of possible words.
The compact strictness result for this family gives a finite exceptional
set such that all positive basis steps in the internal disk, restricted
to any compact set avoiding the exceptions, can be realized at a common
smaller radius \(s<r\). Apply it to \(K_b\). Its infinite orbit forces
\(R\le s<r\). At a nonpositive radius the disk generators are trivial, so
any putative edge words could be replaced by empty words at \(R\), which
the positive-radius result excludes.

Above \(R\), the uniform deflation construction supplies one prescribed
word per positive basis direction. The maximum of their five lengths
bounds the entire graph.

Lean formalizes the compact walk in `TDCSG.Walls.StarWalk` and the
threshold in `TDCSG.Walls.StarWalkThreshold`.
