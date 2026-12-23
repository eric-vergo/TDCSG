# Referee report on the winding spectrum at tangency

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The written finite coding, joint record limit, spectral moments and signed
asymptotics pass independent review. The joint limit for all isolated
fixed points uses o-minimal uniform finiteness. The general-profile
argument uses the same input when counting isolated points.
[Proof and experiment](physics-tangent-spectrum.md) ·
[Plate 12](../figures/physics/12-tangent-spectrum.svg)

## Mathematical checks

- A block of $qN$ letters has angle $2\pi Nx_h$ because each letter
  preserves its radius. Conjugating the left block by $z\mapsto1-z$
  gives the right block with the same rotation direction. The two
  auxiliary steps are the left block followed by the right block.
  The adjacent radii at site $i$ use $x_i,x_{i-1}$, so the boxes at
  the stated width give positive height, disjoint winding intervals
  and arguments in a continuous branch. The derivative bounds give a
  contraction of at most $1/(4N)$ on the complete boxes. Compactness
  in the product topology gives continuity of the inverse coding.
  Invertibility recovers all symbols from one site, and the strict
  height and winding margins give isolation in each fixed-point set.
- The global bound $|j_i-Nx_i|<1$ holds with the floor convention
  at a centre. The adjacent activations sum to at most one, so a
  shift of the labels by one embeds every marked record in the
  larger trace count. The trace counts retain the start and allow
  shorter periods, including the repeated-variable constraints
  at $p=1,2$. Uniform contraction on compact inner grids gives
  the lower bound with no prescribed relation between $h$ and $N$.
  Each uncertain edge contributes at most $m^{p-1}$ mesh tuples,
  and at degree one there is at most one uncertain diagonal cell.
- The isolated-count argument fixes the floor labels as real
  parameters in the family. The actual rotation then uses sine
  and cosine only on a bounded argument interval. At integer
  parameters the tuple is uniquely determined by its starting
  site, and a globally isolated fixed point supplies an isolated
  point of the corresponding fibre. Cylindrical cell decomposition
  bounds the number of singleton cells uniformly. The remaining
  floor vectors lie near the range faces or contact hyperplanes,
  so their normalized count vanishes when the inner margin goes
  to zero. [Van den Dries and Miller](https://doi.org/10.1007/BF02758635)
- Summing the finite cosine vectors gives every eigenvalue of the
  winding matrix with the stated alternating sign. The scaled
  eigenvalues admit a common summable moment bound at each $p\ge2$.
  At $p=1$ the volume is $1/2$, equal to the conditionally convergent
  series. Deleting the minimum coordinate gives a chain of $p-1$
  variables and the factor $1/2$. The alternating permutations
  and the chain generating function yield the stated volumes
  and formal determinant. The physical word uses even powers.
  [Elkies's kernel and polytope](https://arxiv.org/abs/math/0101168)
- Squaring the inverse signed matrix gives the sign
  $(-1)^{M+1}$ on the tridiagonal matrix. Its characteristic
  recurrence gives the zero equation in the small inverse
  hyperbolic coordinate. The lower bound applies to every nearby
  zero, and the separate contraction produces one at the matching
  scale. At fixed power $2k$ only the linear term in the last
  logarithm can contribute degree $k-1$ in $M$. At $k=2$ the
  first term's linear coefficient vanishes because the inverse
  hyperbolic sine is odd. This gives the parity and coefficient
  in (8). The growth estimate concerns the transfer spectrum.
- For general profiles the block about zero uses the same radius
  at its two endpoints and different consecutive radii about one.
  Each strict circle intersection has two smooth choices. Circle
  contacts and shortest-turn ties are null by slicing. At one
  word, the repeated opposite radius makes a tie force the
  incoming displacement to be perpendicular to the line of the
  centres. The opposite radius is then fixed by the current one.
  On finitely many interior boxes the shortest-turn branch is
  constant, and the signed grid sums cancel in one coordinate.
  Uniform finiteness bounds the remaining isolated counts for
  definable profiles.

The two-sided rim contraction supplied the coding method. The
tangent boxes give the boundary readout a guaranteed distance
$\sqrt{h/(2N)}$ from the sign boundary. An elementary multiplicity
bound near tangency would remove the external input. The two-step
system with one pair of winding labels close to the contact line
is a direct test of such a bound.

## Verification

- Lean 4.36.0 ran the standalone script using only its standard
  library. It passed 288 exact volume brackets, 144 even signed
  trace comparisons and 80 leading-coefficient checks. Direct
  enumeration of ordered cyclic tuples and alternating permutations
  independently checked 42 small brackets and the signed and
  unsigned traces through degree six at $M=6$.
- The script replayed 88 marked codes, including all 84 two-step
  codes at $N=8$. The largest coordinate discrepancies were below
  $3.451\cdot10^{-15}$ after the first block and
  $6.7821\cdot10^{-11}$ after the full two-block word. At each
  starting site the second block used the actual output from the
  first. These are floating-point residuals. The written
  contraction gives existence, uniqueness in the boxes and
  isolation. The general arguments are outside the script.
- An independent scratch run generated a byte-identical SVG. An
  added newline caused the byte check to fail and an unsupported
  option produced the usage error. The XML contains 42 drawn
  matching-side returns and 21 winding pairs, with distinct
  highlights for the two marked starts. Rendering with librsvg at
  $1400\times740$ and visual inspection confirmed the point
  placement, legends and spectral labels.

From the repository root, run

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/TangentSpectrum.lean --check
~~~
