# Routing two-disk research

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../LICENSE)

The eleven project roles in `.codex/agents/` cover ten specialist directions
and cross-topic generalist work. File names follow the pattern
`tdcsg_generalist.toml`. Every role can author work or independently review
another author’s result.
The coordinator chooses the model for each assignment and owns
the research cycle, integration and publication.

## Choose a role

| Project role | Assignments and starting points |
| --- | --- |
| [tdcsg_generalist](../.codex/agents/tdcsg_generalist.toml) | [Finite-phase surplus memory and frozen-key additions review](proofs/referee-report-surplus-golden.md), [Slow resonance and active triple review](proofs/referee-report-resonance-triples.md), [Simultaneous spin matching and cyclic sensor review](proofs/referee-report-spin-sensor.md), [Pulse duration and table correlations review](proofs/referee-report-pulse-hexagon.md), [Real character readings and exact reflected-loss memory review](proofs/referee-report-thermal-loss.md), [Six-edge group table review](proofs/referee-report-tetrahedron.md), [Frozen fivefold observer and parallel boundary review](proofs/referee-report-golden-transfer.md), [Reduced switches, mixed triples and approximate memory review](proofs/referee-report-triples-memory.md), [Anonymous stride recovery review](proofs/referee-report-anonymous-stride.md), [Signed mixed-order spelling review](proofs/referee-report-mixed-spelling.md), [Calibrated entries and spectrum matching review](proofs/referee-report-entry-collision.md), [Real jets, hidden location and duration review](proofs/referee-report-jet-location-duration.md), [Weighted cuts and collective memory rate review](proofs/referee-report-weighted-orbit.md), [Collective memory and registered selection review](proofs/referee-report-memory-registration.md), [Sevenfold palindromes and mixed frame review](proofs/referee-report-restricted-cycle.md), [Spin registers, matrix integrals and outer entry review](proofs/referee-report-spin-stride-entry.md), [Pulse duration and stride review](proofs/referee-report-duration-stride.md), [Rational character rows and erasure decoder review](proofs/referee-report-rational-zoom.md), [Finite preparations and local selection review](proofs/referee-report-purity-local.md), [Signed caps and switch substitution review](proofs/referee-report-cap-substitution.md), [Prime tensors, spin clocks and Mellin identities](proofs/referee-report-prime-clock-spectrum.md), [Spin readings, spectra and calibrated tests](proofs/referee-report-spin-blind-mark.md), synthesis, [Gaussian pair records and cyclic traces](proofs/physics-heat-records.md), [heat record review](proofs/referee-report-heat-records.md), [capacity and chord review](proofs/referee-report-capacity-observer.md), [moving rates and planar rank review](proofs/referee-report-crossover-rank.md), [thermal tensor, exterior spin and multiplication review](proofs/referee-report-thermal-spin-spectrum.md), [thermal cover, memory and edge review](proofs/referee-report-cover-memory-edge.md), [random first passage and moving boundaries](proofs/smoothing-random-extremes.md), [six-site spin lifts](proofs/smoothing-square-lift.md), [marked disk returns](proofs/physics-marked-returns.md), [first exits and reciprocal clocks](proofs/holonomy-exit-walk.md), [divisibility under refinement](proofs/holonomy-exit-refinement.md), [eight-bin zero control](proofs/holonomy-exit-zero.md), [radii](supercritical-radii.md), [disk-word continuation costs](algebraic-continuation.md), [affine and parameter holonomy](holonomy.md), and [suspension clocks](suspension.md) |
| [tdcsg_quasicrystals](../.codex/agents/tdcsg_quasicrystals.toml) | [Added ports on a frozen fivefold photograph](proofs/walls-golden-additions.md), [Frozen finite phase and parallel ties](proofs/walls-golden-transfer.md), [Registered phase selection and circular crop counts](proofs/walls-golden-registration.md), [Local Penrose selection and residue marks](proofs/walls-golden-local.md), [Fivefold and sevenfold chord tests](proofs/walls-chord-observer.md), [Penrose selection](proofs/walls-observer-penrose.md), [interior word depth and limiting bodies](proofs/walls-depth-window.md), [zoom boundaries and tiling covers](proofs/walls-zoom-boundary.md), [depth near criticality](proofs/walls-zoom-scale.md), [full depth photos versus Penrose](proofs/walls-golden-pair.md), [crop counts and edit costs](proofs/walls-golden-crop.md), [pair frequencies and diffraction](proofs/walls-golden-correlation.md), Fibonacci switch budgets, window ties, other orders and exterior walls |
| [tdcsg_boundary](../.codex/agents/tdcsg_boundary.toml) | [Exact radius-two duration for every cutoff from eight](proofs/walls-pulse-cutoff.md), [Finite crossover at radius two](proofs/walls-edge-crossover.md), [Noisy period recovery and timing](proofs/walls-pulse-duration.md), [Marked circular laws and translated flags](proofs/walls-marked-mean.md), [Boundary tests](proofs/physics-boundary.md), [fast-center recovery](proofs/smoothing-edge-recovery.md), [returning scans](proofs/walls-scan.md), [marked radial reconstruction](proofs/physics-radial-scan.md), [two-list stability](proofs/physics-gate-recovery.md), [square gate recovery](proofs/physics-square-gate.md), [unknown exit width](proofs/holonomy-scale-recovery.md), [sharp finite exit designs](proofs/holonomy-width-design.md), graph transport, plane folding, [tenfold spin readout](proofs/walls-ten-fold.md) and address costs |
| [tdcsg_tensors](../.codex/agents/tdcsg_tensors.toml) | [Cube and fifth roots from shared states](proofs/physics-hexagon-tensor.md), [Shared indices and hidden group tables](proofs/physics-tetrahedron.md), [Stochastic entry collisions and paired gaps](proofs/holonomy-entry-collision.md), [Stable images, ranks and stride spectra](proofs/holonomy-stable-stride.md), [Prime Fourier cuts and sparse spectral tests](proofs/physics-prime-tensor.md), Direction 3, [thermal detector degree](proofs/holonomy-thermal-tensor.md), geometry from [shared indices](continuation-tensors.md), [permutation wires](orbit-tensors.md), [finite Taylor records](proofs/tensor-taylor.md), [calibrated strip recovery](proofs/tensor-strip-recovery.md), [annular Gram determinants](proofs/tensor-annulus-gram.md), [simultaneous rank recovery on laminar cuts](proofs/tensor-laminar.md), [field and grid bounds](proofs/tensor-laminar-field.md), [permutation tests for two errors](proofs/tensor-laminar-power.md) and [triangle rank at modulus two](proofs/tensor-laminar-sparse.md) |
| [tdcsg_quantum](../.codex/agents/tdcsg_quantum.toml) | [One extra survivor with finite spin phases](proofs/physics-surplus-memory.md), [Approximate memory under flagged erasure](proofs/physics-approximate-orbit.md), [Orbit budget for collective memory](proofs/physics-weighted-orbit.md), [Collective memory under flagged erasures and unknown faults](proofs/physics-collective-memory.md), [Finite coherent preparations at the purity edge](proofs/physics-purity-list.md), [Quantum error correction](walls.md), stationary and moving alphabets, erasures, [matching codes on adjacent squares](proofs/walls-matching-code.md), [exact joint square capacity](proofs/physics-square-census.md), [natural boundaries of the optimal dimensions](proofs/physics-square-boundary.md), [phase-register capacity](proofs/physics-phase-code.md), [optimal qubit recovery](proofs/physics-qubit-recovery.md), [worst-input recovery from overlapping records](proofs/physics-record-radius.md) and [finite ancilla budgets for readable flags](proofs/physics-flag-budget.md) |
| [tdcsg_holography](../.codex/agents/tdcsg_holography.toml) | [Exact memory on the frozen transfer apparatus](proofs/physics-loss-circulation.md), [Hidden loss disks and coherent alignment](proofs/physics-hidden-location.md), [Coherent grouping after finite occupation erasure](proofs/physics-zoom-decoder.md), [Equal coherent spectra and phase references](proofs/physics-blind-spectrum.md), [Regional observables](proofs/physics-holography.md), [primitive three-label readout](proofs/physics-primitive-readout.md), reconstructible subspaces, [positive simultaneous detectors](proofs/physics-simplex-detector.md), [adjoint tests](proofs/physics-simplex-adjoint.md), [triangle phase](proofs/physics-cyclic-selector.md), [controlled loop products](proofs/physics-loop-selector.md), [overlapping erased records](proofs/physics-record-holonomy.md), [joint readout of the square action](proofs/physics-action-readout.md) and [signed sector bounds](proofs/physics-square-census.md) |
| [tdcsg_spin](../.codex/agents/tdcsg_spin.toml) | [Simultaneous matching and signed cyclic laps](proofs/physics-spin-wrap.md), [Signed mixed-order spelling at one site](proofs/walls-mixed-spelling.md), [Strict spin masks and permutation words](proofs/physics-spin-mask.md), [Signed transport and minimum clock dimension](proofs/physics-spin-clock.md), [Exterior odds and marked chords](proofs/walls-spin-odds.md), [Spin transport](proofs/physics-spin.md), [collective memory on the smooth triangle](proofs/physics-triangle-memory.md), [literal-word selectors](proofs/walls-spin-selector.md), [signed saturation edges](proofs/physics-signed-edge.md), [multiset recovery and ordered marks](proofs/physics-spin-multiset.md), entanglement, renormalization, [fivefold weak mixing](proofs/walls-weak-mixing.md), [spatial propagation and compact operators](proofs/walls-spin-propagation.md) and critical behavior |
| [tdcsg_spectra](../.codex/agents/tdcsg_spectra.toml) | [Cyclic acquisitions and phase budgets](proofs/holonomy-cyclic-sensor.md), [Anonymous stride blocks and local factors](proofs/holonomy-anonymous-stride.md), [Stride matrix Mellin integral and determinants](proofs/holonomy-stride-mellin.md), [Paired cotangent sums and the Dirichlet functional equation](proofs/holonomy-cotangent-spectrum.md), [Multiplication and polygon geometry](proofs/holonomy-multiplicative-spectrum.md), [Arithmetic spectra](proofs/physics-spectral.md), [dyadic tangent returns](proofs/physics-dyadic-return.md), [analytic clocks and positive cut mixtures](proofs/physics-return-clock.md), [reciprocal grid identification and coprime multiplication](proofs/holonomy-reciprocal-grid.md), [arithmetic classification at every size](proofs/holonomy-clock-classification.md), [periodic phase blocks](proofs/physics-phase-sector.md), [same-state zeros](proofs/physics-phase-compression.md), clocks and Hilbert–Pólya tests |
| [tdcsg_smoothing](../.codex/agents/tdcsg_smoothing.toml) | [Slow resonance, order ambiguity and moving windows](proofs/smoothing-slow-resonance.md), [Crossings before entry and detuned decoding](proofs/referee-report-collar-transport.md), [First outer entry and pulse replay](proofs/smoothing-outer-entry.md), Smoothly varying rotations, [vanishing caps and split support](proofs/smoothing-signed-cap.md), [passage clocks at moving rates](proofs/smoothing-twist-crossover.md), [fast-center recovery](proofs/smoothing-edge-recovery.md), [random twists and occupation laws](proofs/smoothing-random-twist.md), [finite Fourier orbits](proofs/smoothing-fourier-orbit.md), [simultaneous density](proofs/smoothing-tuples.md), [common invariant measures](proofs/smoothing-invariant.md), [rim coding and periodic lifts](proofs/smoothing-rim.md), [marked returns at tangency](proofs/smoothing-tangent.md), [first escape from a finite hard orbit](proofs/smoothing-escape.md) and comparison with [sharp disk tests](supercritical-radii.md) |
| [tdcsg_algebraicity](../.codex/agents/tdcsg_algebraicity.toml) | [Critical active triples and itinerary recovery](proofs/critical-active-triples.md), [Reduced switches and separately centered triples](proofs/critical-reduced-pair.md), Algebraicity of thresholds, [sevenfold palindromes and mixed frame tests](proofs/critical-restricted-cycle.md), [prime-power substitutions and escaping tubes](proofs/critical-switch-substitution.md), [planar rank, mixed gaps and varying tubes](proofs/critical-planar-rank.md), [finite frame heights](proofs/critical-depth-height.md), [projection gaps](proofs/critical-projection-height.md), [mixed frame gaps](proofs/critical-mixed-frame-gap.md), [frame count bounds and radius algorithms](proofs/critical-frame-rate.md), [three-block test and fixed lens](proofs/critical-fixed-lens.md), [critical orbit measure](proofs/critical-orbit-dimension.md), [crossing components at the overlap maximum](proofs/critical-strip-marker.md), finite isolation, [order-seven bounds](proofs/seven-frontier.md) and parameter dependence |
| [tdcsg_continuation](../.codex/agents/tdcsg_continuation.toml) | [Real character readings and the odd gate](proofs/holonomy-real-thermal.md), [Positive real samples of periodic Dirichlet entries](proofs/holonomy-real-jet.md), [One rational reading of a character row](proofs/holonomy-rational-row.md), [Signed samples and path domains](proofs/holonomy-spin-germ.md), Direction 10, analytic continuation along arbitrary complex paths, [scalar residues and jets](proofs/holonomy-residue.md), [word atlases](proofs/holonomy-word-atlas.md), [periodic Dirichlet series](proofs/holonomy-periodic-series.md), [logistic power-cover residues](proofs/holonomy-thermal-cover.md), [finite return resolvents](proofs/holonomy-return-resolvent.md), [single-cut identification](proofs/holonomy-finite-clock.md), [dyadic natural boundaries](proofs/holonomy-natural-boundary.md), [sharp finite exit designs](proofs/holonomy-width-design.md), intrinsic chart rings, finite tests and [branch fidelity](proofs/holonomy-branch-detector.md) and [finite differential-obstruction tests](proofs/holonomy-jet-obstruction.md) |

## Start and refresh

In a fresh trusted project session with a role selector, request a role by
name, for example “Use tdcsg_algebraicity to review the split-chord
hypotheses.” Select its name as the agent type and choose the model
separately. See the [subagent configuration guide](https://learn.chatgpt.com/docs/agent-configuration/subagents).
If the launcher lacks a role selector, pass the entire `developer_instructions`
field as the brief or direct the assignee to read that exact TOML before
starting. Give the question, allowed paths, expected evidence and whether
the assignment is authorship or independent review.

Every role begins from the assigned checkout and consults
`notes/research-brief.md`, `notes/research-map.md` and `notes/agent-ledger.md`
when present. Keep all three local and untracked. Use the
actual Lean definitions and declarations even when the local notes are
absent. After gathering targeted context, stage compact, nonvacuous
statements on those definitions in Lean. Test examples, counterexamples
and finite certificates there, then prove and build. Check fresh
downstream examples through public imports and inspect axioms before
writing a short article or report that names the verified declarations
and any remaining gaps.

An independent reviewer starts with the actual definitions, theorem types,
hypotheses and proofs. Rebuild and run fresh downstream checks before
consulting the report. When a result changes a role's scope, refresh its
versioned briefing and affected cross-references. Check TOML parsing,
role names and links, then have another agent test discovery and an
assignment against the actual project.

For a cross-topic example, use the [one-flag construction](proofs/physics-pulse.md)
and its [independent review](proofs/referee-report-pulse.md). The generalist
checks the literal disk placements and delay reference. The spectra and
continuation roles can then check how the measured coefficients enter
the signed interpolation, periodic germ and two Mellin evaluations.

The coordinator counts each assignment once when the agent launches,
under its primary role. Follow-ups and secondary briefs add no runs.
Give each direction one specialist research assignment per cycle.
Among directions still due a turn, start with the fewest research
launches in the ledger and use direction number for ties. Independent
reviews and generalist work do not consume specialist turns. After all
ten turns, synthesize across topics before starting the next cycle.

## Example handoff

Ask `tdcsg_boundary` for a four-register example in which one common
word moves an ordered pair along a critical grid edge. Require the two
actual sites, chronological letters and all intermediate disk tests.
Give those same data to `tdcsg_quantum` to check recovery of an
off-diagonal logical matrix unit after one known erasure. Record whether
the decoder needs collective motion or also handles independently chosen
words. Assign a fresh reviewer to replay the example through public
imports and test an incorrect motion hypothesis. Pass the difference
to `tdcsg_holography` as a question about which observations preserve
coherence.

## Portable goal

The model policy below is specific to this project’s research campaign,
and all role files leave the choice of model open.

```text
/goal Discover what geometry, arithmetic and information two rotating disks generate, preserve and recover. Build on the TDCSG library, notes/research-map.md and notes/research-brief.md. Follow AGENTS.md.

Pursue ten independent, connected tracks.

1. Quasicrystals. Test Hearn’s Penrose observation in a single point’s interior orbit above the first critical radius, Fibonacci dynamics, substitutions, cut-and-project sets, exterior rotations and moving walls.
2. Boundary reconstruction. Relate arcs, transported tests, orbit cuts, covering radii and lossless encodings of the plane.
3. Tensor geometry. Recover intrinsic and disk geometry from correlations. Develop arithmetic tensor geometry and invariants.
4. Quantum information. Construct quantum and hybrid codes. Prove recovery and capacity bounds under motion, erasure, approximation and noise.
5. Holography. Study observable algebras, complementary recovery, nonorthogonal detectors and emergence of bulk geometry.
6. Spin and dynamics. Study spin transport, fermions, entanglement, renormalization, mixing and phase transitions.
7. Spectra. Test entropy, arithmetic spectra, clocks, spectral statistics and Hilbert–Pólya proposals.
8. Smooth rotations. Compare sigmoid, Fourier and other regularizations. Study invariant measures, escape, boundary layers, symbolic dynamics, entropy and singular limits.
9. Algebraicity. Determine whether all critical radii are algebraic across equal and mixed orders, including seven. Favor general proofs, effective bounds and transcendence tests over isolated exact values.
10. Analytic continuation. Develop algebraic continuation independently within and beyond TDCSGs. Study residues, jets, germ spaces, monodromy, holonomy and parameter loops. Recover geometry from rings. Test universal disk-word atlases, fixed algebra maps, finite certificates and branch distinguishability. Separate exact equivalence, computability and numerical stability.

Use .codex/agents/ and notes/research-agents.md. Give each track one substantive specialist assignment per cycle, including tdcsg_tensors for 3 and tdcsg_continuation for 10. Log each launch once in notes/agent-ledger.md. Among unserved tracks choose the fewest lifetime research runs first, then track number. Reviews and generalist work do not consume turns. After all ten, run cross-track synthesis with tdcsg_generalist. Repeat continuously. Revisit all tracks after major discoveries.

Keep one coordinator. Delegate research, proofs, computation and independent review. Explicitly select GPT-6.3 Astra or GPT-6.2 Sol per assignment, at most two of each concurrently. Queue excess work. Supply role instructions directly when needed. Refresh briefings from current sources.

After targeted context, work Lean-first. Stage compact nonvacuous statements on actual definitions and use Lean to test counterexamples and certificates. Prove, build and check public imports and axioms before writing prose. Use Mathlib style without sorry, native_decide or new axioms. Give self-contained Lean proofs of needed external results and check the literature. Record failed approaches, open questions and next tests. Distinguish Lean proofs, written arguments, experiments and conjectures.

Independently review definitions, types, hypotheses, proofs and fresh downstream checks before reading report prose. Maintain the paper, Lean library, paired figures, reproducible experiments and reports. Keep prose concise and name checked declarations and gaps. Verify integrated builds, examples, tests and kernel replay. Work in /Users/eric/Github/TDCSG-wt-continuation on codex/holonomy. Keep the map, brief and ledger local. Periodically push reviewed checkpoints including role definitions to that branch only.
```
