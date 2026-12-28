/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGCompute.Args
import TDCSGCompute.Ball
import TDCSGCompute.CertCheck
import TDCSGCompute.CircleFilter
import TDCSGCompute.CirclePoint
import TDCSGCompute.Closure
import TDCSGCompute.Disk
import TDCSGCompute.Field
import TDCSGCompute.Group
import TDCSGCompute.Orbit
import TDCSGCompute.Perm
import TDCSGCompute.RelCheck
import TDCSGCompute.RelClosure
import TDCSGCompute.SelfTest
import TDCSGCompute.Spec
import TDCSGCompute.Store
import TDCSGCompute.Thresholds
import TDCSGCompute.Tower
import TDCSGCompute.Validity

/-!
# The exact orbit engine

The modules of the engine, without the command line `TDCSGCompute.Main`. The library needs core Lean
only.
-/
