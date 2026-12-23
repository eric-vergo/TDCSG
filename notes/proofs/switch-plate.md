# Two switch tables on one finite orbit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

![Sixteen sites in a finite fivefold orbit and the two readings of those sites](../figures/tiling/switch.svg)

At the radius $r_* = \sqrt{6-\sqrt5}$, label the same sixteen sites of the zero orbit in two ways. Both labelings give eight distinct four-bit words by strict affine cuts. The standard reading has an optimal logical dimension of two under any known single-coordinate erasure. The star reading has optimal dimension one. The standard words occur at four taps of one mechanical word. The star words cannot all occur at four fixed taps even with a separate phase for every row. [Lean replay](../../scripts/plates/SwitchPlate.lean)

## Physical paths and cuts

The disk centres are $-1$ and $1$. Write $L^\pm$ and $R^\pm$ for turns of $\pm 2\pi/5$ about those centres. Read a path from left to right, starting at zero. The eight right-hand endpoints $p_i$ have positive real part and increasing slopes $\operatorname{Im}p_i / \operatorname{Re}p_i$. Exchanging $L$ and $R$ in a path gives the endpoint $-p_i$. Each chord joins successive turn endpoints. Lean checks the closed-disk membership tests, including the turns that use a rim. The paths select sixteen sites from a finite orbit of seventy-one points. [Exact paths and slopes](../../TDCSG/Tensor/FiniteSwitchPlate.lean) · [Orbit count](../../TDCSG/Tensor/FiniteSwitchOrbit.lean)

| Index $i$ | Path to $p_i$ | Standard at slot $i$ | Star at slot $i$ | Standard mechanical start mod 9 |
|---:|---|:---:|:---:|---:|
| 0 | $R^+$ | `0000` | `0000` | 1 |
| 1 | $L^+R^+R^+$ | `1000` | `1000` | 8 |
| 2 | $R^+R^+$ | `1100` | `1100` | 6 |
| 3 | $L^-R^+R^+$ | `1110` | `1110` | 4 |
| 4 | $L^+R^-R^-$ | `1111` | `1111` | 2 |
| 5 | $R^-R^-$ | `0111` | `1101` | 0 |
| 6 | $L^-R^-R^-$ | `0011` | `1001` | 7 |
| 7 | $R^-$ | `0001` | `0001` | 5 |

Each bit groups two of the antipodal pairs. The two right-hand points assigned to that bit give a one if they lie on opposite sides of the separator. For slot $k$, choose a line through zero with slope between directions $k-1$ and $k$, or below the first direction when $k=0$. The right-hand point $p_i$ is above that line exactly when $k\le i$. The switches are `01230123` and `01232103`, including the closing flip. The dashed line has slope equal to the mean of the slopes at indices 4 and 5. Its upper side contains right-hand representatives 5, 6 and 7, giving `0111` and `1101` under the two assignments. The strict witnesses persist with independent small perturbations of the sites, and the exact affine partition menus persist with them. [Cut synthesis](switch-synthesis.md) · [Displayed separator and tables](../../scripts/plates/SwitchPlate.lean)

## Mechanical words and erasure

For the standard reading use the zero-intercept lower mechanical word of slope $4/9$. At each listed start read the entries at offsets $0,2,4,6$. The word has period nine, so the listed residues suffice. The displayed cuts themselves come from the finite zero orbit. The mechanical word supplies an independent realization of their table. [Common table](pattern-synthesis.md) · [Mechanical check](../../scripts/plates/SwitchPlate.lean)

For the star reading the first three bits form the nested chain `000`, `100`, `110`, `111`, with the last bit free. On any fixed four taps the mechanical phase language has at most eight words. If it contains the eight masked star rows, they exhaust it. Reflection of phase, with a small offset to handle floor ties, reverses every two-tap reading. Two prefix columns have equal polarities under any fixed mask. Their projection has only one of the two mixed readings, which contradicts reflection. [Phase reflection and the obstruction](star-table.md)

A four-qubit register supported on the standard rows admits the orthonormal codewords
$(\lvert 0000\rangle + \lvert 1111\rangle)/\sqrt2$ and
$(\lvert 1100\rangle + \lvert 0011\rangle)/\sqrt2$.
They correct any known singleton erasure. The optimum for each support ranges over arbitrary complex amplitudes. The geometric paths supply the basis words. Coherent preparation and recovery are operations on the register. [Common-table optimum](pattern-capacity.md) · [Star optimum](star-capacity.md)

## Reproduce

The replay evaluates the exact cyclotomic coefficients with floating-point trigonometry for the SVG. Disk outlines, screen coordinates and text placement are for display. The orbit membership, separator signs, switch tables and logical dimensions are checked in Lean. Run from the repository root. The second command compares bytes without writing the SVG.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/SwitchPlate.lean --plate
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/SwitchPlate.lean --check
```
