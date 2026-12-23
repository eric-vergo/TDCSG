# The marked spin reading and its arithmetic continuation

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**One integer sample decides whether a translated Dirichlet series can
continue through one.** The sample comes from a centered linear statistic
of a finite probability array. Its entire interpolation also yields the
[thermal kernel](holonomy-thermal-cover.md) and a finite cotangent sum.
For a primitive character the kernel carries the inverse character. We
give the constants for both signs of the Fourier transform.

## The observation

Let $N\ge1$, $E(j)=e^{2\pi i j/N}$ and use representatives $0\le k<N$.
Fix a real gain $\epsilon$. The positive-exponent modes and their
negative-exponent synthesis are
$$
 F_0(t)=1,\qquad
 F_k(t)=\epsilon e^{i\pi t(1-2k/N)}\quad(1\le k<N),\qquad
 p_j(t)=\frac1N\sum_k E(-jk) F_k(t).
$$
The nonconstant modes interpolate the signed shift that moves site
$j$ to $j-1$ and negates deviations from the background. The frequencies
chosen here lie strictly between $-\pi$ and $\pi$. The marked detector
$a:\mathbb Z/N\to\mathbb C$ measures
$$ W_a(t)=\sum_j a(j)p_j(t). $$
There is no complex conjugation on $a$. This construction takes the
interpolation and the labeled measurement as data. It does not derive
a spin frame from a disk turn, implement nonintegral time by disk words
or recover the mark from an unmarked spectrum.

For real time these modes belong to the exceptional family
$F_k=cb^k$ for $k\ne0$, with $c=\epsilon e^{i\pi t}$,
$b=e^{-2\pi i t/N}$ and $cb^N=\bar c$. If the masses are relabeled
by a unit $v$, a character reading changes by $\chi(v)$, directly
by a change of index. The [marked chord](walls-spin-odds.md) and
the [thermal observation](holonomy-thermal-cover.md) motivate keeping
this information distinct from a list of eigenvalues.

**Site theorem.** The sites and all fixed readings are entire in $t$.
The mass is one at complex time. At real time the sites are real, and
strict positivity at every site and time is equivalent to
$(N-1)|\epsilon|<1$. For all $n\in\mathbb Z$,
$$
 p_j(n)=\frac1N+\epsilon(-1)^n
 \left(\mathbf1_{j=-n}-\frac1N\right).
$$

**Proof.** Fourier inversion recovers the modes, hence the mass.
Reality follows by pairing $k$ with $-k$, including the fixed index
at $N/2$ for even $N$. Entirety follows by finite summation. The
triangle inequality gives $|Np_j-1|\le(N-1)|\epsilon|$ on the real
axis. At an integer $n$ the nonconstant modes are
$\epsilon(-1)^n E(-nk)$. Summing them proves the sample formula.
The lower bound is attained at $t=1,j=-1$ for nonnegative gain and at
$t=0,j=0$ for nonpositive gain. The case $N=1$ gives just the
constant law.

## A centered detector and both continuations

Write
$$
 r_a(j)=\frac1N\sum_l a(l)E(lj),\quad
 d(k)=r_a(-k),\quad x=e^{-2\pi i t/N},\quad
 H_d(x)=\sum_{m\ge1}d(m)x^m\quad(|x|<1).
$$
Assume $r_a(0)=0$. Then
$$
 W_a(n)=\epsilon(-1)^n a(-n),\qquad
 W_a(t)=\epsilon e^{i\pi t}(1-x^N) H_d(x)\quad (|x|<1).
 \tag{1}
$$
Any observations accumulating at a finite point on distinct times
determine the entire $W_a$ uniquely. With known $\epsilon\ne0$ they
also determine $a$, since each index is represented by some $-n$.
These are uniqueness results for exact data. There is no claim of
stable extrapolation.

**Proof.** The first identity follows from the site theorem. For the
second, exchange two finite sums to get $W_a=\sum_k d(k)F_k$.
Here $d(0)=0$ removes the constant mode. The thermal kernel in
[the library](../../TDCSG/Continuation/ThermalCoverSeries.lean)
equals the displayed series in the disk. Splitting off its first
period starting at index zero leaves $x^NH_d(x)$, giving (1).
Without $d(0)=0$ the inserted term of index zero would change the
answer. Every nonzero point of the disk is attained by taking a
logarithm. The origin has $H_d(0)=0$. Entire uniqueness follows by
the identity theorem.

For a positive loop of index $j$, set $d_j(m)=E(jm)d(m)$. Write
$D_j(s)$ for the [periodic continuation](holonomy-periodic-series.md)
of $\sum_{m\ge1}d_j(m)m^{-s}$ from $\Re s>1$. Fourier inversion
gives $r_d(j)=a(j)/N$. For any $n\in\mathbb Z$ and $\epsilon\ne0$
this yields
$$
 \lim_{v\to0} v H_d(E(-n)e^{-v})
 =\lim_{s\to1}(s-1)D_{-n}(s)
 =\frac{W_a(n)}{N\epsilon(-1)^n}.
 \tag{2}
$$
The first limit uses the rational thermal kernel near the marked
point. Both limits are punctured complex limits. Indeed, the two
limits equal $r_d(-n)$ by the [loop residue theorem](../../TDCSG/Continuation/ThermalCover.lean).
The periodic path criterion now gives the exact test for a continuous
path starting in $\Re s>1$. The series germ for $D_{-n}$ lifts along
that path if and only if $W_a(n)=0$ or the path avoids one at **every**
time. A vanishing sample permits even an interior visit. In particular
$D_0$ is entire precisely when $a(0)=0$. Centering by itself only
ensures the entire continuation of the series for $a$.

## Primitive characters and the two finite expressions

Let $\chi$ be primitive of conductor $N>1$. The [primitive residue
formula](../../TDCSG/Continuation/ThermalCoverCharacter.lean)
implies $r_\chi(0)=0$ and
$$
 d(k)=r_\chi(-1)\chi^{-1}(k),\qquad
 r_\chi(-1)=\frac1N\sum_j\chi(j)E(-j)\ne0,\qquad
 r_\chi(-1)r_{\chi^{-1}}(j)=\frac{\chi(j)}N.
$$
The last identity is $r_d(j)=\chi(j)/N$. This agrees with the
[classical finite expansion](https://dlmf.nist.gov/27.10.E12)
after reversing the argument. The sign matters for an odd character.
Equation (1) therefore gives
$$
 W_\chi(t)=\epsilon e^{i\pi t}(1-x^N)r_\chi(-1)H_{\chi^{-1}}(x)
 \qquad(|x|<1).
$$
For $u>0$ and nonzero gain, $x=e^{-2\pi u/N}$ at $t=-iu$.
The two expressions for the normalized reading are
$$
 \frac{W_\chi(-iu)}{2\epsilon\sinh(\pi u)}
 =r_\chi(-1)H_{\chi^{-1}}(e^{-2\pi u/N})
 =-\frac{i}{2N}\sum_j\chi(j)\cot\frac{\pi(j-iu)}N.
 \tag{3}
$$
Here $H$ can be evaluated by a finite rational expression or
by the absolutely convergent series. The ordinary Dirichlet
series for the same inverse table admits a unique entire continuation
by its zero mean and the identity theorem in $s$.

**Proof of the cotangent expression.** For each site put
$z=E(-j)x$ and $\beta=\pi(j+t)/N$. At every complex time
$$
 Np_j=1-\epsilon e^{i\pi t}+
 \epsilon e^{i\pi t}\sum_{k=0}^{N-1}z^k.
$$
If $\sin(\pi t)\ne0$, then
$e^{i\pi t}(1-z^N)=2i\sin(\pi t)$, so $z\ne1$.
Since $z=e^{-2i\beta}$, we have
$(\cot\beta+i)(1-z)=2i$. Thus the geometric sum yields
$$
 Np_j=1-\epsilon\cos(\pi t)+\epsilon\sin(\pi t)\cot\beta.
$$
The constant terms cancel for a centered mark. At $t=-iu$ use
$\sin(-i\pi u)=-i\sinh(\pi u)$. Integral times are removable for
the finite reading and are covered by the sample formula.

## Through the common Mellin strip, written proof

The next steps use the [cotangent partial fractions](https://dlmf.nist.gov/4.22.E3)
and the [beta integral](https://dlmf.nist.gov/5.12.E1).
For related cotangent representations and Taylor coefficients see
[Franke, Lemma 2.7 and Proposition 2.10](https://link.springer.com/article/10.1007/s40993-021-00250-4).
We derive the relation to check the convention against the
[classical functional equation](https://dlmf.nist.gov/25.15.E5).

Write $R(u)$ for (3). Expand each cotangent symmetrically in
the residue class $j$. The indices $j+Nk$ for $-M\le k\le M$
and $0\le j<N$ run from $-MN$ to $MN+N-1$. Removing the last
$N-1$ terms costs $O_N(1/M)$ for fixed $u>0$. The zero coefficient
vanishes. Pairing $\pm n$ then gives
$$
 R(u)=-\frac{i}{2\pi}\sum_{n=1}^\infty
 \chi(n)\left(\frac{1}{n-iu}-\frac{\chi(-1)}{n+iu}\right)
 =
 \begin{cases}
 \displaystyle\frac{u}{\pi}\sum_{n=1}^\infty\frac{\chi(n)}{n^2+u^2}
       & \chi(-1)=1,\\[4pt]
 \displaystyle-\frac{i}{\pi}\sum_{n=1}^\infty\frac{n\chi(n)}{n^2+u^2}
       & \chi(-1)=-1.
 \end{cases}
$$
A direct interchange of absolute sums and integrals fails in the
desired strip. Instead both character tables have bounded partial
sums by centering and periodicity. Abel summation bounds the truncated
exponential sums by $O_N(e^{-2\pi u/N})$. For the rational sums the
two weights on positive integers are decreasing or unimodal, each
bounded by $O((1+u)^{-1})$. Their total variation is bounded by twice
the maximum, so Abel summation gives the same bound for the truncated
weighted sums, uniformly in the cutoff. After multiplication by
$u^{\Re s-1}$ these bounds are integrable for $0<\Re s<1$.

Integrate finite sums and use dominated convergence. For the rational
kernels substitute $u=nv$. The remaining integrals are
$\int_0^\infty v^{b-1}/(1+v^2)\,dv=\pi/(2\sin(\pi b/2))$
with $b=s+1$ or $s$, by the beta integral and
[gamma reflection](https://dlmf.nist.gov/5.5.E3).
The character series converge locally uniformly on $\Re s>0$ by
partial summation, so there they agree with their entire continuations.
Consequently
$$
 r_\chi(-1)\left(\frac{N}{2\pi}\right)^s\Gamma(s)L(s,\chi^{-1})
 =
 \begin{cases}
 L(1-s,\chi)/(2\cos(\pi s/2)) & \chi(-1)=1,\\
 -iL(1-s,\chi)/(2\sin(\pi s/2)) & \chi(-1)=-1.
 \end{cases}
$$
The identity continues meromorphically by uniqueness. This argument
also works for composite primitive conductors. For an imprimitive
character the proportionality to the inverse table can fail. For
instance, lift the nontrivial character modulo three to level six.
Its values on residues $1,5$ are $1,-1$ and all others vanish.
Then $d(2)=(E(-2)-E(2))/6\ne0$ although $\chi^{-1}(2)=0$.
Use the full table $d$ in (1) and (2).

## Formal scope and tests

All Lean results here are in `TDCSG.Continuation.SpinGerm`.

* [Sites](../../TDCSG/Continuation/SpinGermBasic.lean) proves the
  prescribed Fourier transform, normalization, reality, sharp strict
  positivity, entire dependence and signed integer samples.
* [Kernel](../../TDCSG/Continuation/SpinGermKernel.lean) proves (1),
  the primitive specialization and exact recovery of the mark from
  accumulating readings at known nonzero gain.
* [Continuation](../../TDCSG/Continuation/SpinGerm.lean) proves (2),
  the path test, uniqueness for a centered Dirichlet series and
  the convergent exponential sum for (3).
* [Cotangent](../../TDCSG/Continuation/SpinGermCotangent.lean) proves
  the finite cotangent identities, including both equalities in (3).
  The Mellin proof above, from the infinite partial fractions onward,
  is outside these modules. A next formal test is to pass from Mathlib's
  `cot_series_rep'` to the common symmetric cutoff with an explicit
  error bound, keeping a complex odd character as a sign check.

Run the [downstream tests](../../scripts/continuation/SpinGerm.lean) from the project root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.SpinGermCotangent
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/SpinGerm.lean
```

The script constructs the quartic character at five with $\chi(2)=i$.
It checks both signed samples at $\pm2$, the wrong-sign Gauss factor,
a translated path obstruction and the positivity endpoint at four.

**Numerical control.** To reproduce the finite precision check,
use the following arrays in order from residue zero, plus the pointwise
product of the first and third arrays extended periodically to fifteen.
$$
 (0,1,-1),\ (0,1,0,-1),\ (0,1,i,-i,-1),\
 (0,1,-1,-1,1),\ (0,1,0,-1,0,-1,0,1).
$$
Use $\epsilon=0.8/(N-1)$. For $-2N\le k\le2N$ check mass, reality and
positivity at $t=k/3$ and the signed reading at $t=k$. At
$u=1/4,1/2,1,2$, compute (3) directly from the sites, from the
cotangents and from the first 400 positive exponential terms with
conjugate coefficients. The largest absolute discrepancy in the
integer readings and comparisons to the direct lower-ray reading
was below $6\cdot10^{-16}$ in a double precision run. Replacing
$r_\chi(-1)$ by $r_\chi(1)$ gave an error exceeding $0.52$ for
the quartic array. An even character alone would miss that defect.
These checks give no estimate for noisy analytic continuation.
