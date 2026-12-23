# Independent checks of the Penrose and smooth word plates

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Plate 16](../figures/walls/16-penrose-defect.svg) has 292 distinct sites
and 104 incidences of changed sites with the twenty lines. On
[plate 17](../figures/walls/17-smooth-word.svg) all four plotted seeds
pass clockwise replay before rounding. The
[experiment](walls-cycle-experiments.md) uses two different smooth
survivors. Only the smaller one enters the Lean four-symbol theorem.

## Reproduction and scope

From the project root with Lean 4.36.0, run the
[generator](../../scripts/plates/WallPlates.lean) twice, comparing SHA-256
digests of every SVG and the printed output across runs.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/WallPlates.lean
shasum -a 256 notes/figures/walls/*.svg
```

The runs agreed byte for byte. Plates 1–15 also matched the tracked
files. The generator creates one relative directory and writes seventeen
fixed names there. I checked the directory components and targets for
symlinks in this checkout. Use a trusted checkout since the writer
follows existing links.

I inspected both native 1200 × 680 PNGs rendered by `rsvg-convert`.
The text, signed shifts, table and legend fit their panels. The physical
rim boundaries nearly coincide at this size. Read the four colours in
the scaled inset. Its markers fit inside their rectangles, and the
crossing caption refers to a subpath in each strip. The inset marker
size and caption affect only plate 17. The seed rounding warning in the
experiment concerns replay precision. Neither changes a computation.

With `import TDCSG` I checked the observer theorem at radius eight, the
membership difference at one, line containment at parities zero and one,
the sharp identity and the entropy bound at order five and width $1/100$.
The corresponding declarations, `word_eq_cycle`, `localized`,
`tendsto_word` and `large_displacement` reported only `propext`,
`Classical.choice` and `Quot.sound`. These checks used built modules.
The finite enumerations and the arguments below are separate from
the Lean theorems.

## Penrose counts

I enumerated all five coordinates in $[-5,5]$ independently, filtering
by weight and physical radius. The Parseval bound in the experiment
suffices. For each normal, sum the coordinates against cyclic shifts of
$(4,-1+\sqrt5,-1-\sqrt5,-1-\sqrt5,-1+\sqrt5)$ to get four times the
physical component. Pairing these five results with the coordinates
gives $4|P|^2$. Conjugating the coefficients gives the internal tests.
For this finite list the two rational shifts $\pm 1/10000$ preserve the
sign of every tested nonzero margin and resolve each tie. Integer
brackets for $10^{18}\sqrt5$ with lower endpoint $2236067977499789696$
and width one resolved every nonzero comparison.

| Weight | Both | Even only | Odd only | Changed on two lines |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 30 | 8 | 5 | 3 |
| 2 | 70 | 13 | 20 | 3 |
| −2 | 70 | 20 | 13 | 3 |
| −1 | 30 | 5 | 8 | 3 |

No selected point lay exactly at radius eight. Matching by colour and
position gave a bijection with the SVG dots to within $3\cdot10^{-8}$
physical units. All twenty chords had endpoints on the required line
and circle within $10^{-6}$. Every printed witness and every incidence
count agreed. At $1$ the two tight normals are indexed by $1,4$ and
both have negative real part, so only the odd shift enters.

### Counting along the edges

Here is a second way to get 92. Rotate to normal zero and take positive
weight $w=1,2$. Write $D_k=e_k-e_{-k}$ with indices modulo five.
For fixed weight and physical component, differences of labels have
central coefficient $a$ and remaining pair sums $u,v$ satisfying
$a+u+v=0$ and $2a+(\varphi-1)u-\varphi v=0$. Thus $a=u=v=0$,
so the differences form the integer span of $D_1,D_2$.

Start at $e_{-1}$ for weight one or $e_0+e_{-2}$ for weight two.
Use the following bases for the differences.

| Weight | First vector | Second vector | $\ell$ |
| ---: | --- | --- | --- |
| 1 | $D_1$ | $D_2$ | $1$ |
| 2 | $D_2$ | $D_1-D_2$ | $\tau=\varphi-1$ |

The first vector goes to the opposite endpoint, since the endpoint
labels project internally to the two vertices saturating that normal
in the [scaled pentagon](walls-penrose-defect.md). In the physical plane
its length is $b\ell$, where $b=2\sin(2\pi/5)$. The second vector is
$\tau$ times the first physically and $-\varphi$ times it internally,
by the fifth-root sine ratios. Thus a label with coefficients $m,n$
is interior to the internal edge exactly when $0<m-n\varphi<1$.
For each $n\ne0$ take $m=\lceil n\varphi\rceil$. The signed distance along
the physical line from its normal foot is
$b\ell(m+n\tau-1/2)$. This is odd in $n$ and strictly increasing.
Include the squared normal offset $(d_0/2)^2$ when testing the disk.

At weight one the radii for $n=1,2$ are about $4.041,9.014$.
At weight two the radii for $n=3,4$ are about $7.472,10.549$.
Every interior tie changes parity since its normal has nonzero real
part. Consequently each line contributes two or six interior points.
At a corner the two horizontal signs must agree. In cyclic order of
the internal normals the signs are $+,+,-,-,+$, with three agreeing
adjacent pairs including the wrap. Negating the layer interchanges
parities. The interiors contribute $10\cdot2+10\cdot6=80$, and the
four layers add twelve distinct corners counted twice in the incidence
table. This construction recovered exactly the same 92 labels.
It also gives the centred-disk leading coefficient
$20(1+\varphi)/(b\sqrt5)$ with bounded remainder, since
$m+n\tau=n\sqrt5+O(1)$ and all twenty offsets are fixed.

## Smooth word checks

I independently generated all closed paths from each starting sign by
choosing one of two same-sign edges or a sign change at each step.
For each word I started the scaled squared radii at one, made fourteen
sequential sweeps using arguments of reconstructed complex numbers,
then tested the forward maps for both twist signs. The generator
instead updates simultaneously from zero using inverse cosines.
For $h=0.01,0.005$ and $1\le n\le4$, the largest individual half-step
error in this second run was below $3.5\cdot10^{-13}$. At $h=0.005$,
$n=4$, checking every pair of initial sites gave minimum separation
about $1.55\cdot10^{-12}$. A step residual gives no bound by itself
on the error in the initial point or on accumulated forward error.

At $h=0.01$ the four clockwise upper examples gave the displayed
readings and inset coordinates, with return errors below
$6\cdot10^{-11}$ after ten literal letters at zero and ten at one.
Using the printed six decimals gave errors from $0.013$ to $0.099$.
In order of increasing strip endpoint the squared output radii are
approximately $0.2763,3.7401,0.2658,3.7012$. Each pair straddles
$[0.9025,1.1025]$. The [Lean proof](smoothing-horseshoe.md) obtains
a crossing by trimming the image path.

### Finite cycles by contraction, a written proof

Use centres $0,1$, common radius one, integer order $q>0$, identical
squared-radius logistic profiles of width $0<h\le1/100$, and $2q$
letters at zero followed by $2q$ at one. Take the positive turn sign. Complex conjugation
gives the other sign. Set $F(x)=2/(1+e^x)$,
$T(z)=1-e^{2\pi iF((|z|^2-1)/h)}z$ and $W=T^2$.
The radial rotation is inverted by reversing its sign and the exchange
$z\mapsto1-z$ is its own inverse, so integer half steps are defined.

**Claim.** For each integer $n\ge1$, exactly $9^n+1$ points fixed by
$W^n$ satisfy $\big||T^jz|^2-1\big|\le3h$ at every integer half step.
Exactly $2\cdot4^n$ points fixed by $W^n$ belong to the explicit
[strip survivor](../../TDCSG/Smoothing/HorseshoeCoding.lean) used in
the proof of `logistic`.

Take indices modulo $L=2n$ with index zero distinguished. For any such
orbit set $x_j=(|z_j|^2-1)/h$. Since $|1-z_j|^2=1+hx_{j-1}$, the real
part is $(1+h(x_j-x_{j-1}))/2$. On $[-3,3]^2$ write

$$
g(x,y)=\frac{1+h(x-y)}{2\sqrt{1+hx}},\qquad
\theta(x,y)=\arccos g(x,y).
$$

The numerator lies in $[0.94,1.06]$ and the square root in
$[0.98,1.02]$. Hence $0.46<g<0.55$ and
$\pi/4<\theta<5\pi/12$. Each imaginary part has nonzero sign
$\sigma_j\in\{+1,-1\}$. The arguments of $z_j$ and $1-z_{j+1}$
are $\sigma_j\theta(x_j,x_{j-1})$ and
$-\sigma_{j+1}\theta(x_j,x_{j+1})$. Equality of their moduli and
the rotation give a unique integer $m_j$ with

$$
F(x_j)=t_j(x)=m_j-
\frac{\sigma_j\theta(x_j,x_{j-1})+
      \sigma_{j+1}\theta(x_j,x_{j+1})}{2\pi}.
$$

Since $e^3<23$ (for example $e\le 5/2+(1/6)/(1-1/4)$),
$1/12<F(x_j)<2-1/12$. For $++$ the subtracted term belongs to
$(1/4,5/12)$, and for $--$ to its negative. A sign change puts it
in $(-1/12,1/12)$. Thus the only possible windings are $1,2$ for
$++$, $0,1$ for $--$, and $1$ for a change. Conversely, every listed
choice gives $1/4\le t_j(x)\le7/4$ on the whole cube. Same signs
give one choice in each strip and a change gives neither strip.

Fix any closed path with these windings. On $[-3,3]^L$ apply
$H_j(x)=\log((2-t_j(x))/t_j(x))$. Its image lies in
$[-\log7,\log7]^L$. In the maximum norm,

$$
|g_x|+|g_y|
\le h\left(\frac{1}{0.98}+\frac{1.06}{4(0.98)^3}\right)<1.32h.
$$

The inverse cosine derivative has magnitude below two on this range.
Thus $4h$ bounds the Lipschitz constant of each angle even if the two
neighbour indices coincide. Each $t_j$ has constant at most $4h/\pi$.
As $2/(t(2-t))\le32/7$ on $[1/4,7/4]$, the whole map has constant
at most $128h/(7\pi)<0.06$. The closed cube is complete, so there is
one fixed vector. For an approximate vector $v$ in the cube the distance
to it is at most $\|H(v)-v\|_\infty/0.94$ in real arithmetic.
An interval enclosure of this residual would give a certification
test distinct from replaying the complex half step.

Reconstruct $z_j$ from its real part above and imaginary part
$\sigma_j\sqrt{1+hx_j-(\Re z_j)^2}$. The bound $g<1$ makes the
radicand positive. Now $1-z_{j+1}$ has modulus $|z_j|$ and the
required argument modulo $2\pi$ by the fixed-vector equation.
Hence $T(z_j)=z_{j+1}$ including the wrap. Distinct pointed paths
give distinct starting sites since forward iteration determines every
sign and winding. This proves a bijection for these finite cycles.

The number of pointed paths is $\operatorname{tr}(M^{2n})$ for
$M=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$,
with eigenvalues $3,1$. This gives $9^n+1$. For a periodic point
in the Lean survivor, all half-step readings lie in the two strips,
so $|x_j|\le\log 7<3$ and the sign is constant. Conversely, each
constant-sign path gives strip readings everywhere, including the
initial second radius by periodicity. Both radii lie in
$[0.95,1.05]$ since $|x_j|\le3$. Thus these paths satisfy every
condition of the survivor. Two signs and two edges per half step
give $2\cdot4^n$.

| $n$ | Fixed in layer | Least period $n$ in layer | Fixed in strips | Least period $n$ in strips |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 10 | 10 | 8 | 8 |
| 2 | 82 | 72 | 32 | 24 |
| 3 | 730 | 720 | 128 | 120 |
| 4 | 6562 | 6480 | 512 | 480 |

These are points. Subtract smaller least periods dividing $n$ to get
the least-period columns, then divide those by $n$ to count orbits.
Both widths gave the same counts in the independent enumeration,
including when restricted to constant signs.

The result counts only periodic points in the two specified sets.
It leaves the full-plane count and the classification of nonperiodic
fibres open. A next test is to prove the same estimates in Lean on the
finite cube, then treat bounded sequences with a free initial second
radius. For [spectral clocks](physics-spectral.md), extra periodic
points still give only integer multiples of the same letter time.
