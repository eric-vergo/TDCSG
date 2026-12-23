/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import Lean

/-!
# The names in the prose of the blueprint exist

Verso resolves the declarations that a statement names in `(lean := "…")`, but a name in code type in
running text is only text. This check reads every inline code span of the chapters and of the page of
the figures' theorems, and requires each span that looks like a name to be

* a declaration, by its full name, or by its last components when it is one of this repository or of
  PILean,
* a namespace or a module, or
* a file or folder of the repository, when it has a slash or a file extension.

A span looks like a name when it consists of identifier components and has a dot, an underscore or a
capital letter after a small one. The few such spans that name something else are in `otherNames`.

Run it from the repository root, after `lake build TDCSGBlueprint TDCSGExamples TDCSGTests`, with

```sh
lake env lean --run scripts/CheckProseNames.lean
```
-/

open Lean System

namespace CheckProseNames

/-- The modules whose declarations the prose may name: what the chapters import, so that a name in
the prose is a declaration checked with the site, the running examples, the figures and their
tests. -/
def modules : Array Name :=
  #[`TDCSGBlueprint, `TDCSGExamples, `TDCSGFigures, `TDCSGFigureTheorems, `TDCSGTests.Films,
    `TDCSGTests.Motions, `TDCSGTests.FramePair, `TDCSGTests.FrameWords, `Comparator.FiveDisk.Solution]

/-- Spans that look like names and name something other than a declaration, a module or a file. -/
def otherNames : List String :=
  ["figure_links", "_full", "_keys", "_spec",  -- a command, and endings of names
    "S.Infinite", "sInf",  -- a term with a variable, and an exported name of `InfSet`
    "Axioms.lean"]  -- a file that the reader is asked to write

/-- The roots of the names that may be shortened to their last components. -/
def shortRoots : List Name := [`TDCSG, `TDCSGCompute, `TDCSGFigures, `TDCSGExamples, `TDCSGTests,
  `FiveDisk, `PILean, `PILeanVerso]

/-- The inline code spans of a line of Verso, without formulas (`` $`…` ``). -/
partial def spans (line : String) : List String :=
  go line.toList false
where
  /-- Reads up to the next span; `math` says whether the last character was a dollar sign. -/
  go : List Char → Bool → List String
    | [], _ => []
    | '`' :: cs, math =>
      let ticks := 1 + (cs.takeWhile (· == '`')).length
      let (body, rest) := close ticks (cs.drop (ticks - 1)) []
      if math then go rest false else String.ofList body :: go rest false
    | c :: cs, _ => go cs (c == '$')
  /-- Splits at the next run of exactly `n` backquotes. -/
  close (n : Nat) : List Char → List Char → List Char × List Char
    | [], acc => (acc.reverse, [])
    | '`' :: cs, acc =>
      let run := 1 + (cs.takeWhile (· == '`')).length
      if run == n then (acc.reverse, cs.drop (run - 1))
      else close n (cs.drop (run - 1)) (List.replicate run '`' ++ acc)
    | c :: cs, acc => close n cs (c :: acc)

/-- The lines of prose of a file with their numbers: code blocks and metadata blocks are left out,
and everything before `#doc`. -/
def proseLines (path : FilePath) : IO (Array (Nat × String)) := do
  let mut out := #[]
  let mut inside := false
  let mut fence := false
  let mut metadata := false
  let mut number := 0
  for line in ← IO.FS.lines path do
    number := number + 1
    if line.startsWith "#doc" then inside := true
    else if line.startsWith "```" then fence := !fence
    else if !fence && line.startsWith "%%%" then metadata := !metadata
    else if inside && !fence && !metadata then out := out.push (number, line)
  return out

/-- Whether a span consists of identifier components and has the shape of a compound name. -/
def looksLikeName (s : String) : Bool :=
  let parts := s.splitOn "."
  let cs := s.toList
  parts.all (fun p => !p.isEmpty && isIdFirst p.front && p.toList.all isIdRest) &&
    cs.any Char.isAlpha && (parts.length > 1 || s.contains '_' ||
      (cs.zip (cs.drop 1)).any fun (a, b) => a.isLower && b.isUpper)

/-- Whether a span is written as the path of a file or folder. -/
def looksLikePath (s : String) : Bool :=
  s.toList.all (fun c => c.isAlphanum || "/._-".contains c) &&
    ((s.contains '/' && !s.startsWith "/" && !s.startsWith "-") ||
      [".lean", ".md", ".py", ".toml", ".yml", ".css", ".js", ".json", ".cert"].any
        fun e => s.endsWith e && s != e)

/-- The proper suffixes of a name, as strings, together with the name. -/
def suffixes (n : Name) : List String :=
  let parts := n.components.map (·.toString (escape := false))
  (List.range parts.length).map fun i => ".".intercalate (parts.drop i)

/-- The names of the environment that the prose may use. -/
def known (env : Environment) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for m in env.header.moduleNames do out := out.insert m.toString
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    if shortRoots.contains n.getRoot then
      for s in suffixes n do out := out.insert s
    out := (out.insert (n.toString (escape := false))).insert (n.getPrefix.toString (escape := false))
  return out

/-- The files of the check. -/
def files : IO (List FilePath) := do
  let chapters ← FilePath.readDir "blueprint/TDCSGBlueprint"
  let chapters := chapters.map (·.path) |>.filter (·.extension == some "lean")
  return (["blueprint/TDCSGBlueprint.lean", "TDCSGFigureTheorems.lean"] : List FilePath) ++
    (chapters.qsort (toString · < toString ·)).toList

/-- Runs the check; the exit code is 1 when a name does not exist. -/
unsafe def run : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map ({ module := · })) {} (trustLevel := 1024)
  let names := known env
  let mut checked := 0
  let mut failures := #[]
  for file in ← files do
    for (n, line) in ← proseLines file do
      for s in spans line do
        if otherNames.contains s then continue
        if looksLikePath s then
          checked := checked + 1
          unless ← FilePath.pathExists s do failures := failures.push s!"{file}:{n}: no file {s}"
        else if looksLikeName s then
          checked := checked + 1
          unless names.contains s do failures := failures.push s!"{file}:{n}: no declaration {s}"
  for f in failures do IO.println f
  IO.println s!"{checked} names and paths, {failures.size} not found"
  return if failures.isEmpty then 0 else 1

end CheckProseNames

unsafe def main : IO UInt32 := CheckProseNames.run
