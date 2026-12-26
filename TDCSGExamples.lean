/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGExamples.Exact
import TDCSGExamples.Reach
import TDCSGExamples.Bridge
import TDCSGExamples.Running
import TDCSGExamples.CriticalLevels
import TDCSGExamples.ProofTree

/-!
# The running examples as instances of the proof

The running examples are computed with exact numbers, labels and searches of `TDCSGFigures.Data`,
which does not import Mathlib. This library proves that those definitions agree with the ones of the
proof (`TDCSGExamples.Exact`, `TDCSGExamples.Bridge`) and states the running examples of the finite
half for the center graph, the good levels and the words of the proof (`TDCSGExamples.Running`). For
the films it proves that no level is good from the critical radius on
(`TDCSGExamples.CriticalLevels`) and checks the tree of statements that the film on checking the
proof draws (`TDCSGExamples.ProofTree`).
-/
