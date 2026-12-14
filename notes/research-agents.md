# Routing two-disk research

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../LICENSE)

The ten project roles in `.codex/agents/` carry mathematical context across
sessions. File names follow the pattern `tdcsg_generalist.toml`. Every role
can author work or independently review another author’s result.
The coordinator chooses the model for each assignment and owns
the research cycle, integration and publication.

## Choose a role

| Project role | Assignments and starting points |
| --- | --- |
| [tdcsg_generalist](../.codex/agents/tdcsg_generalist.toml) | Synthesis, [radii](supercritical-radii.md), [continuation](algebraic-continuation.md), germs, [holonomy](holonomy.md) and [suspension clocks](suspension.md) |
| [tdcsg_quasicrystals](../.codex/agents/tdcsg_quasicrystals.toml) | [Penrose selection](proofs/walls-observer-penrose.md), Fibonacci budgets, window ties, other orders and exterior walls |
| [tdcsg_boundary](../.codex/agents/tdcsg_boundary.toml) | [Boundary tests](proofs/physics-boundary.md), graph transport, plane folding and address costs |
| [tdcsg_tensors](../.codex/agents/tdcsg_tensors.toml) | Geometry from [shared indices](continuation-tensors.md), [permutation wires](orbit-tensors.md) and cut measurements |
| [tdcsg_quantum](../.codex/agents/tdcsg_quantum.toml) | [Quantum error correction](walls.md), stationary and moving alphabets, erasures and recovery |
| [tdcsg_holography](../.codex/agents/tdcsg_holography.toml) | [Regional observables](proofs/physics-holography.md), reconstructible subspaces and information shared across regions |
| [tdcsg_spin](../.codex/agents/tdcsg_spin.toml) | [Spin transport](proofs/physics-spin.md), entanglement, renormalization and critical behavior |
| [tdcsg_spectra](../.codex/agents/tdcsg_spectra.toml) | [Arithmetic spectra](proofs/physics-spectral.md), clocks and Hilbert–Pólya tests |
| [tdcsg_smoothing](../.codex/agents/tdcsg_smoothing.toml) | Smoothly varying rotations, singular limits and comparison with [sharp disk tests](supercritical-radii.md) |
| [tdcsg_algebraicity](../.codex/agents/tdcsg_algebraicity.toml) | Algebraicity of thresholds, finite isolation, [order-seven bounds](proofs/seven-frontier.md) and parameter dependence |

## Start and refresh

In a fresh trusted project session with a role selector, request a role by
name, for example “Use tdcsg_algebraicity to review the split-chord
hypotheses.” Select its name as the agent type and choose the model
separately. See the [subagent configuration guide](https://learn.chatgpt.com/docs/agent-configuration/subagents).
If the launcher lacks a role selector, pass the entire `developer_instructions`
field as the brief or direct the assignee to read that exact TOML before
starting. Give the question, allowed paths, expected evidence and whether
the assignment is authorship or independent review.

Begin from the assigned checkout. Read `notes/research-brief.md` and
`notes/research-map.md` when present and keep both untracked. Use the
linked articles and actual theorem declarations even when the local
notes are absent. Check conventions, hypotheses and public imports
before treating a summary as current. When a result changes the scope
of a role, refresh its versioned briefing and affected cross-references.
Check TOML parsing, role names and links, then have another agent test
discovery and an assignment against the actual project.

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
/goal Continue TDCSG research through regular passes over all nine topics.
Study Penrose and quasicrystal selection, boundary reconstruction and folding,
tensor geometry, quantum correction, holography, spin and critical behavior,
arithmetic spectra, smooth rotations and singular limits, and algebraicity.
Connect them to radii, continuation and germs, analytic and parameter
holonomy, and suspension return and letter clocks. Use the roles in
.codex/agents/ and notes/research-agents.md. Keep one coordinator. Choose
each task's model explicitly, with at most two GPT-6.3 Astra and two
GPT-6.2 Sol agents concurrently, subject to tighter runtime limits.
Queue further work. Read notes/research-brief.md and notes/research-map.md
when present and keep both untracked. Refresh claims from the checkout.
Record one incoming idea, outgoing implication, obstacle and next test per
topic. Synthesize after each pass and revisit affected questions after
discoveries. Seek proofs and counterexamples, separating experiments,
written arguments and verified results. Make experiments reproducible.
Stage compact nonvacuous Lean statements before proofs. Use Mathlib style
and no sorry, native_decide or new axioms. Verify builds, public examples,
axioms and kernel replay. Give self-contained Lean proofs of required external results.
Keep the paper and paired figures aligned with the proofs. Require independent
review of real artifacts and record review reports. Follow user and project
instructions. Make regular branch checkpoints. Only the coordinator may
push reviewed work, only to codex/holonomy.
```
