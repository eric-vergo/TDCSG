# What survives erasure of the arithmetic control?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At modulus six encode a qubit at residues $1,2$. The two unit branches
send these to $1,2$ and $5,4$. The decoder relabels each residue by
the row and column below, then forgets the row.

| Syndrome | Output 0 | Output 1 |
| --- | --- | --- |
| 0 | 1 | 2 |
| 1 | 5 | 4 |
| 2 | 0 | |
| 3 | 3 | |

The last two rows complete an isometry on **all** residues. For each
unit both columns have the same syndrome, so the logical coherence
survives. [`six_branch`, `six_cross` and `six_recovers`](../../TDCSG/Physics/PhaseCode.lean)
check the individual amplitudes, the cross terms between any two units
and the channel after erasure. Every nonzero superposition has rank two
and both squared Schmidt coefficients are $1/2$. Six is the smallest
modulus supporting a full-rank qubit with at least two units.

## Channel and optimum

With $q,K>0$ use orthonormal logical columns $J_i$ on all residues modulo
$q$. The control is uniform on the units $U$, with $h=|U|$. The
[phase preparation](physics-phase-sector.md) acts by
$$
a\longmapsto h^{-1/2}\sum_{u\in U}|u\rangle\otimes R_u a,
\qquad (R_u a)(n)=a(un).
$$
The input is normalized. For a nonzero vector use its normalization.
Discard the entire control. A fixed decoder receives the residue alone,
applies an isometry to a logical system and a finite environment, then
discards the environment. Correction is exact on every matrix unit.
[`Recovers.reference`](../../TDCSG/Physics/PhaseCodeChannel.lean)
extends this to arbitrary untouched reference indices entry by entry.

For a unit character $\psi$ of conductor $f_\psi$ put
$d_\psi=\tau(q/f_\psi)$, where $\tau$ counts positive divisors.
The character projection $P_\psi$ has this dimension by
[`finrank_sector`](../../TDCSG/Physics/PhaseCodeSpace.lean).
The primitive polynomial coefficients give linear coordinates.
The [capacity theorems](../../TDCSG/Physics/PhaseCodeCapacity.lean)
and [rank specializations](../../TDCSG/Physics/PhaseCodeFull.lean)
give the following maxima.

| Condition on every nonzero input | Maximum $K$ | Lean test |
| --- | --- | --- |
| Squared Schmidt weights $p_\psi$ | $\min_{p_\psi>0}d_\psi$ | `achievable_iff` |
| Exact rank $r$, $1\le r\le h$ | $r$th largest $d_\psi$, with repetitions | `rankCode_iff` |
| Full rank $h$ | 2 if $q\equiv2\pmod4$, otherwise 1 | `fullCode_iff` |
| Unrestricted | $\tau(q)$ | `unrestricted_iff` |

Weights here are indexed by the character waves, including zeros.
`Weights.spectrum` and `Weights.rank` identify the eigenvalues of
the normalized control matrix and the rank of the actual phase matrix.
At three the dimensions are $2,1$. At six they are $4,2$.

## Proof

Let $T_{ik}$ be the joint environment vector for logical input $i$
and output $k$, omitting the factor $h^{-1/2}$. Exact matrix-unit
correction says $\langle T_{jl},T_{ik}\rangle=h[i=k][j=l]$.
Thus all wrong-output amplitudes vanish. All correct-output vectors
coincide since their pairwise differences have norm zero. Apply this
identity to the Fourier average defining each projection. Isometry of
the decoder yields
$$
\langle P_\psi J_i,P_\psi J_j\rangle=p_\psi[i=j].
$$
Each active sector therefore contains $K$ orthogonal nonzero columns.
Conversely normalize those columns and complete the combined family to
an orthonormal basis. Use the sector as the discarded syndrome and
the column as the output. Extra basis elements receive distinct
syndromes and a fixed output. To attain the bound, independently choose
$K$ orthonormal vectors in every active sector and combine corresponding
columns with coefficients $\sqrt{p_\psi}$.

For [full rank](../../TDCSG/Physics/PhaseCodeWidth.lean), count
characters modulo each prime power and its immediate predecessor.
The count increases except from modulus one to modulus two. A character outside the smaller
image has full conductor. Coprime conductors multiply, giving a
one-dimensional sector whenever $q$ is odd or divisible by four.
For $q=2m$ with $m$ odd, equal character counts show that all
characters descend to $m$. Some have conductor $m$, giving minimum
dimension two. The same two markers $1,2$ work throughout this family
by `pair_code`. Reduction on units to $m$ is bijective and $2$ is a unit
there, so the second marker has trivial stabilizer.

The proof uses a complete loss of the control and exact residue labels.
For flagged loss of reference spins, apply the environment-vector test
separately at each flag. Keep both lost-bit indices in cross terms.
Character masses alone do not check that condition. No spin threshold
or analytic zero count enters this theorem.

Build the public import with

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.PhaseCode
```

A downstream check with an arbitrary reference and a rank obstruction
uses only that import.

```lean
import TDCSG.Physics.PhaseCode

open TDCSG.Physics.PhaseCode

example {R : Type*} (ρ : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (r s : R) :
    ∑ i, ∑ j, ρ (i, r) (j, s) * entry (pair 6) sixDecoder i j 0 1 = ρ (0, r) (1, s) :=
  six_recovers.reference ρ 0 1 r s

example : ¬FullCode 3 2 ∧ FullCode 6 2 ∧ ¬FullCode 6 3 := by
  simp only [fullCode_iff]
  decide

#print axioms achievable_iff
#print axioms fullCode_iff
#print axioms six_recovers
```

[Independent review](referee-report-phase-code-projections.md)
