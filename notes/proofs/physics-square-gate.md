# Square recovery from marked tangent returns

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A single change of measurement turns exponential error growth into a
uniform bound. With $M\ge2$ winding bins, take the raw readings
$Y_1(1),\ldots,Y_1(M-1),Y_2(1)$. For errors of size at most one
in each reading, the sharp worst coordinate error is
$$
 K_M=1+4\frac{4M-2}{4M-5+(-1/3)^{M-2}}.
$$
For $M\ge4$ the sharp uniform bound is $151/25$, attained at four.
Taking all $M$ widths at period one instead costs $4\cdot3^{M-1}-3$.
[Lean](../../TDCSG/Physics/SquareGate.lean) proves these results.
A [separate written argument](#all-widths-at-period-three) gives
vanishing error at period three.

## Measurements and loss

Number bins from zero and set $n=M-1$. The saturated matrix $A_{xi}$
is two for $x+i<n$, one at equality and zero above the line.
In a [marked return](physics-radial-scan.md), the first bin passes a
width-$b$ gate and the next bin supplies the weight. At period $p$,
$$
 Y_p(b)=\sum_{x<b}\sum_{i=0}^n w_i A_{xi}(A^{2p-1})_{ix}.
$$
The closing edge contributes its own side choice.
[GateRecovery](../../TDCSG/Physics/GateRecovery.lean) equates this
matrix formula to the count with side labels. Its period index is $p-1$.

The profiles are real. A decoder receives all readings with arbitrary
additive errors bounded by $\varepsilon$ in each coordinate. Any square
system satisfying $\|w\|_\infty\le K\|Y(w)\|_\infty$ is invertible,
and its inverse has worst error at most $K\varepsilon$. If a unit data
vector has preimage $w$ attaining $K$, then $w$ and $-w$ can both give
zero observed data. Every decoder incurs error at least $K$ for one of
them. Translating both by $|w|$ and the observations by $Y(|w|)$ gives
the same obstruction for nonnegative profiles. Scaling gives every
positive tolerance. Dimension requires at least $M$ scalar readings for
linear identification. See [Sharp and min_readings](../../TDCSG/Physics/SquareGateNoise.lean).
The constants describe these specific lists of readings.

## A terminal condition from one more period

Write $S_k=\sum_{i<k}w_i$, $Y=Y_1$, and $Y(0)=0$. Directly,
$$
 Y(M-k)-Y(n-k)=S_{k+1}+3S_k \qquad(0\le k\le n).
$$
For the second period, $(A^2)_{j0}=4(n-j)+2-[j=0]$ by
[the reversed minimum formula](../../TDCSG/Physics/RadialScan.lean).
Multiplying by row $i$ gives
$$
 (A^3)_{i0}=4(n^2+2n-i^2-i)+[i=n].
$$
Thus $w_n$ has coefficient $4n+1$ in $Y_2(1)$, while the other
coefficients are $8(n^2+2n-i^2-i)$. Successive differences and
$Y(1)=w_n+4S_n$ give
$$
 Y_2(1)=(4n+1)Y(1)+(8n-4)S_n+16\sum_{k=1}^{n-1}kS_k.
$$
[SquareGateCounts](../../TDCSG/Physics/SquareGateCounts.lean) proves
the difference, cubic and summation formulas.

Set $\beta_k=4k+1-(-1/3)^k$, so $\beta_0=0$ and
$3\beta_{k+1}+\beta_k=16(k+1)$. Define
$$
 T=(4n+1-\beta_{n-1})Y(1)
    +\sum_{k=0}^{n-2}(\beta_{k+1}-\beta_k)Y(n-k).
$$
To eliminate the sum of prefixes, put $F_k=\beta_k(Y(n-k)+S_{k+1})$.
The first-period difference gives
$$
 (\beta_{k+1}-\beta_k)Y(n-k)=F_{k+1}-F_k+16(k+1)S_{k+1}.
$$
Summing yields $aS_n=Y_2(1)-T$ with
$a=4n-1+(-1/3)^{n-1}>0$. All coefficients in $T$ are positive
and sum to $4n+1$. Unit errors give $|\Delta S_n|\le C=(4n+2)/a>1$.
The [terminal identity](../../TDCSG/Physics/SquareGateAnchor.lean)
uses raw data throughout.

For $k=n-1,\ldots,1$, subtract $S_{k+1}$ from the first-period
difference and divide by three. This preserves the bound since
$(2+C)/3\le C$. With $S_0=0$ the first $n$ weights cost at most $2C$.
The last weight $Y(1)-4S_n$ costs $1+4C$, attained by data $+1$
in every first-period reading and $-1$ in the anchor.
[SquareGateRecovery](../../TDCSG/Physics/SquareGateRecovery.lean)
proves sharpness. Also $5<K_M\le5+8/(M-1)$. At $M=4$ direct
substitution gives $151/25$. For $M\ge5$ the power in the
denominator has magnitude at most $1/27$, giving $C\le63/50$.

## Forward control

If all widths at period one are available, start at $S_0=0$ and
subtract $3S_k$ from the first-period difference to recover $S_{k+1}$.
Under unit errors, $|\Delta S_k|\le3^k-1$ for $k\le n$. The last step
uses $Y(1)$ alone, giving $1+4(3^n-1)$ for the last weight and a
smaller bound elsewhere. To attain it take $Y(M)=1$ and
$Y(n-k)=(-1)^{k+1}b$ for $0\le k<n$. Induction gives
$$
 S_{k+1}=(-1)^k(3^k(1+2b)-b),\qquad
 w_n=(-1)^n(4\cdot3^{n-1}(1+2b)-3b).
$$
Taking $b=1$ attains the bound. Taking $b=0$ shows that changing
only $Y(M)$ by one already costs $4\cdot3^{M-2}$. These are
[firstOnly_optimal and firstOnly_single](../../TDCSG/Physics/SquareGate.lean).

## All widths at period three

**Written argument, outside the Lean results.** For the $M$ readings
$Y_3(1),\ldots,Y_3(M)$ the sharp amplification has order
$\Theta((\log M)/M^2)$. The absolute tolerance is still on raw
counts. The counts themselves grow with resolution.

Put $h=1/M$, $t_i=(i+1/2)h$, $r=n-i$, $y=1-t_i$, $x=t_j$ for
$j\le i$. The coefficient of degree two in the
[Green formula](physics-gate-recovery.md#a-green-function-for-the-two-marks)
gives
$$
 (A^5)_{jr}=\tfrac43 M^4 P(x,y)+\tfrac{20}3 M^2 R(x,y)+2-[j=i],
$$
where
$$
 P=(1-x^2-y^2)(5-x^2-y^2)+4x^2y^2,\qquad R=x^2+y^2-1.
$$
Indeed the squared hyperbolic parameter in that formula expands
as $-4z+8z^2/3+O(z^3)$ in the generating variable $z$. With $t$
the hyperbolic parameter, the quotient in the Green formula expands as
$$
 2+M^2R\,t^2+M^4P\,t^4/12+O(t^6).
$$
Multiplying by $(1+z)^{-1}$ adds $4M^2R$ and the constant $2-[j=i]$
to the coefficient of $z^2$ obtained by substituting the expansion of $t^2$.
Let $d_i=Y_3(M-i)-Y_3(n-i)$. Then
$d_i=\sum_{j\le i}J_{ij}(A^5)_{jr}w_j$ where $J$ is triangular
with one on the diagonal and two strictly below it. Its inverse
has entries $(-1)^{i-j}J_{ij}$ by cancellation. All diagonal counts
are positive since a path along the saturation edge can retrace it.

**Upper bound.** Write $u_j=(1-t_j)w_j$, $v=Ju$ and
$q_{ij}=(A^5)_{jr}/(M^4 t_i(1-t_j))$. Then
$$
 \frac{d_i}{M^4 t_i}=q_{ii}v_i+
  2\sum_{j<i}v_j\sum_{k=j}^{i-1}(-1)^{k-j}(q_{ik}-q_{i,k+1}).
$$
The leading part of $q$ is $4P/(3t_i(1-x))$. Its diagonal is
$32(1+t_i(1-t_i))/3$ and its first two derivatives in $x$ are
uniformly bounded. To see this, for $t_i\ge1/2$ use
$$
 P=(1-x^2)(5-x^2-6y^2)+y^4,\qquad y\le1-x.
$$
For $t_i<1/2$ exchange $x,y$ in this expansion and use $x\le t_i$.
The same two regions give $|R|=O(t_i(1-x))$. The remaining terms
in $q$ are uniformly $O(h^2)$ since both denominator factors
exceed or equal $h/2$. Consequently $q_{ii}$ stays bounded away
from zero and the inner alternating sum is $O(h)$. Pair consecutive
first differences of the leading term to obtain second differences
of size $O(h^2)$, leaving at most one first difference.

For unit raw data $|d_i|\le2$, whence
$|v_i|\le C/(M^4 t_i)+Ch\sum_{j<i}|v_j|$ with an absolute constant.
Iterating on the partial sums costs at most $(1+Ch)^M\le e^C$.
Thus $\sum|v_i|=O(M^{-3}\log M)$ and
$\|w\|_\infty\le4M\sum|v_i|$.

**Lower bound.** We construct an alternating profile with bounded
raw data after scaling. The envelope cancels a derivative on the
saturation line. Write $H(x,y)=P(x,y)/(1-x)$ and choose
$$
 B(x)=\exp\left(-\int_0^x\frac{1-s}{1+s(1-s)}\,ds\right).
$$
Indeed $H_x/H=(1-x)/(1+x(1-x))$ at $y=1-x$, so
$\partial_x(HB)=0$ there, differentiating with $y$ fixed.
Choose a smooth $\phi$ vanishing up to one and equal to $\log s$
for $s\ge2$. Put $a=h^{1/4}$ and
$$
 w_j=(-1)^j\frac{B(t_j)\phi(t_j/a)}{1-t_j}.
$$
The last coordinate has magnitude comparable to $M\log M$.
We show that every raw reading is $O(M^3)$.

For $f(x)=H(x,y)B(x)\phi(x/a)$ on $[0,t_i]$ one has
$$
 (-1)^i f(t_i)+2\sum_{j<i}(-1)^j f(t_j)
   =(-1)^i\tfrac h2 f'(t_i)+O(h^2).
$$
Here are details of the uniform remainder. Adjacent partial sums
on the left differ by $(-1)^j(f(t_j)-f(t_{j-1}))$. Subtract the
proposed derivative terms. Each increment becomes a signed
trapezoidal error for $f'$, with unsigned kernel
$s(h-s)/2$ against $f'''(t_{j-1}+s)$ on $[0,h]$, up to sign.
Pairing consecutive errors bounds the remainder by
$O(h^3)(\|f'''\|_\infty+\|f^{(4)}\|_1)$, since the integral of
$|f^{(4)}|$ controls the sum of differences between adjacent samples
at fixed $s$. The initial value and derivative vanish. In the
displayed expansion of $P$, the only denominator in $H$ occurs
in $y^4/(1-x)$. Its derivatives through three are bounded and its
fourth derivative has bounded integral since $1-t_i=y$. Derivatives
of $\phi(x/a)$ of orders $1$ through $4$ cost $O(a^{-k})$ at order
$k$, and its value is $O(\log M)$. By the product rule the two norms
in the remainder bound are $O(a^{-4}+\log M)=O(h^{-1})$.

At $x=t_i$, $f'(t_i)=8(1+t_i(1-t_i))B(t_i)(t_i/a)\phi'(t_i/a)$.
These samples have uniformly bounded size and total variation,
since $s\phi'(s)$ is constant beyond two. Alternating sums over
any consecutive indices are therefore bounded. Summing $d_i/M^4$
over any suffix costs $O(h)$ for the leading term, including the
$O(h^2)$ remainders.

For the term with $R$, replace $H$ by
$R/(1-x)=-(1+x)+y^2/(1-x)$. Its first derivative is bounded and
its second has bounded integral. The same alternating sum on the
left is $O(h a^{-2})$ by pairing the successive first differences
and bounding them by $h(\|f'\|_\infty+\|f''\|_1)$. Including the
factor $h^2$ and summing over at most $M$ rows costs $O(h)$.
Finally $\sum_j|w_j|=O(M\log^2 M)$ handles the constant and diagonal
terms after division by $M^4$. This proves the raw bound. The
two opposite scaled profiles give the claimed lower rate for every
decoder. Translating both by their coordinatewise absolute value
preserves the lower bound on nonnegative profiles.

**Arithmetic check.** For $2\le M\le40$, exact rational elimination
on rows formed by multiplying $A$ confirmed both Lean constants
and the quintic entry formula on every allowed edge. For the
third-period list the largest inverse absolute row sums at
$M=4,10,20,40$ were approximately $0.107278$, $0.021605$,
$0.006277$, $0.001786$. Run
`lake env lean --run scripts/physics/SquareGate.lean` at the repository root.
The [script](../../scripts/physics/SquareGate.lean) prints the third-period
loss multiplied by $10^9$ and rounded to the nearest integer.
To reproduce the calculation independently, form the rows
$A_{ri}(A^{2p-1})_{ir}$ indexed by $r$ and accumulate them in
increasing $r$. Select the indicated rows, invert and sum absolute
values along each inverse row. The leading constant at period three
and the best square choice under a fixed maximum period remain open.
