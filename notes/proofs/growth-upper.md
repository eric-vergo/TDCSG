# A uniform bound on crystallographic orbits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Theorem.** Suppose the least common multiple of the two orders lies
in $\{1,2,3,4,6\}$. Let $r,s$ be the closed disk radii at centers
$-1,1$, and put $R=1+\max(r,s)$. For $\max(r,s)\ge0$, every seed $z$
satisfies
$$
|\operatorname{orbit}(z)|
\le 6\left(\left\lfloor\frac73 R\right\rfloor+1\right)^2.
$$
Any exact [affine register](capacity-synthesis.md) on the orbit with
logical dimension $k\ge2$ and arbitrary width satisfies
$$
k\le \frac{25}{3}R^2.
$$
See [GrowthUpper.orbit_le_max and fits_le_max](../../TDCSG/Tensor/GrowthUpper.lean).
The common-radius forms are `orbit_le` and `fits_le`.

## Six choices of rotation

Outside the union of disks the orbit is a singleton. Inside, all images
$w$ have norm at most $R$. By [exists_affine](../../TDCSG/Finiteness.lean)
each image can be written
$$
w=uz+x+y\eta,\qquad x,y\in\mathbb Z,\quad
u\in\mathbb Z+\mathbb Z\eta,\quad |u|=1.
$$
Use $\eta=i$ when both orders divide four, and $\eta=e^{-2\pi i/6}$
when both divide six. In either case $|\eta|=1$,
$|\operatorname{Im}\eta|\ge6/7$ and $\bar\eta=p-\eta$ with $p=0$
or $1$ respectively.

Define $D(w)=\operatorname{Im}(w)/\operatorname{Im}(\eta)$.
For any lattice vector $v=a+b\eta$, its integer coordinates are
$-D(v\bar\eta)$ and $D(v)$. Applied to $u$, these have absolute
value at most $7/6$, hence at most one. The norm equation
$a^2+pab+b^2=1$ leaves four possibilities for $p=0$ and six for
$p=1$, by checking the nine pairs. The
[lattice count](../../TDCSG/Tensor/GrowthUpperLattice.lean)
uses the common bound six.

## Keep the shift when counting translations

For each fixed $u$ put $c=uz$. Applying the same projections to
$w=c+x+y\eta$ gives
$$
|x-D(c\bar\eta)|\le\frac76 R,\qquad
|y+D(c)|\le\frac76 R.
$$
Moving the seed shifts each interval and preserves its length.
Each contains at most $\lfloor 7R/3\rfloor+1$ integers. Multiplying
the two counts and summing over $u$ proves the orbit bound.
Different representations of one site can only decrease the count.

The [distinct-site requirement](../../TDCSG/Tensor/CapacitySynthesisBasic.lean)
`Fits.sites` gives $8k\le|\operatorname{orbit}(z)|$. Since $R\ge1$,
the integer count per axis is at most $10R/3$. This proves the stated
dimension bound.

## Tests and limits

The [public tests](../../scripts/tensor/GrowthUpper.lean) give at most
384 sites at orders two and three with radius two. Dimension 49 would
need at least 392. At orders four and four with radius one half the
integer bound gives $k\le12$. The script also tests unequal radii
and the singleton outside case. Lean's site bound uses the natural
floor, truncated at zero, so it also holds for negative radii.

For common radii, both orders at least two and least common
multiple three, four or six, the [translation grid](growth-grid.md) proves that the exponent two
is sharp. This count includes lattice points without checking their
reachability or their suitability as a bank. Determining a sharp
leading constant requires controlling both losses. Two half turns
also satisfy the upper bound, but their translation directions are
collinear and the square construction does not apply.
