/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
import TDCSGCompute.Spec

/-!
# The command line of `tdcsg-orbit`, split into words and options

`parseArgs` splits a command line. An option that the engine does not know is an error, and so are
an option without its value, an option with a value given twice and a value of `--format` other than
`text` or `lines`: a misspelled option must not run the command with a default value.
-/

namespace TDCSGCompute

/-- Parsed command line: positional words and `--key value` options. -/
structure Args where
  /-- Positional arguments. -/
  pos : Array String := #[]
  /-- Options with values. -/
  opts : Array (String × String) := #[]
  /-- Flags without values. -/
  flags : Array String := #[]

/-- Options that take no value. -/
def flagNames : List String :=
  ["--no-conj", "--conj-points", "--selftest", "--help", "--confirm", "--reps", "--fix",
   "--symmetric", "--no-check"]

/-- Options that take a value. -/
def optionNames : List String :=
  ["-n", "--n", "--r2", "--r", "--lo", "--hi", "--from", "--upto", "--rc", "--unit",
   "--start", "--scale", "--cap", "--threads", "--width", "--format", "--conj-min", "--max-steps",
   "--grid", "--center", "--center-p", "--center-k", "--lens-B", "--cloud-p", "--cloud-k",
   "--rim", "--rim-delta", "--rim-p", "--fix-delta", "--fix-p", "--fix-iter",
   "--orbit-cap", "--total-cap", "--tries", "--eps", "--max-intervals",
   "--terms", "--top", "--near", "--spread",
   "--out", "--max-pieces", "--max-circles", "--max-seconds", "--progress", "--window", "--search"]

/-- Split the command line. A word that starts with `-` and is not a number is an option. `--n` is
another name of `-n`. -/
def parseArgs : List String → (a : Args := {}) → Except String Args
  | [], a => .ok a
  | x :: xs, a =>
    let x := if x == "--n" then "-n" else x
    if flagNames.contains x then parseArgs xs { a with flags := a.flags.push x }
    else if optionNames.contains x then
      match xs with
      | [] => .error s!"{x} needs a value"
      | v :: xs =>
        if flagNames.contains v || optionNames.contains v then
          .error s!"{x} needs a value, but {v} follows"
        else if a.opts.any (·.1 == x) then .error s!"{x} is given twice"
        else if x == "--format" && v != "text" && v != "lines" then
          .error s!"--format is text or lines, not {v}"
        else parseArgs xs { a with opts := a.opts.push (x, v) }
    else if x.startsWith "-" && !(parseRat x).isSome then
      .error s!"unknown option {x} (see tdcsg-orbit --help)"
    else parseArgs xs { a with pos := a.pos.push x }

/-- The value of an option. -/
def Args.get? (a : Args) (k : String) : Option String :=
  (a.opts.find? (·.1 == k)).map (·.2)

/-- A rational option with a default. -/
def Args.rat (a : Args) (k : String) (dflt : Rat) : Except String Rat :=
  match a.get? k with
  | none => .ok dflt
  | some v =>
    match parseRat v with
    | some q => .ok q
    | none => .error s!"{k} expects a rational number, not {v}"

end TDCSGCompute
