/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import Lean.Data.Json

/-!
# Building against another commit of PILean

`lakefile.toml` pins PILean at a commit on GitHub. This script makes the workspace use another
commit, one that exists only in a local clone too, and changes no committed file. Run it from the
root of the repository:

```sh
lean --run scripts/UsePILean.lean ../PILean            # the clone's current commit
lean --run scripts/UsePILean.lean ../PILean REVISION   # a branch, a tag or a commit of the clone
lean --run scripts/UsePILean.lean --pinned             # back to the pins of lakefile.toml
```

It writes `.lake/package-overrides.json`, whose entries Lake takes in place of those of
`lake-manifest.json`: PILean (`pilean`) and its Verso adapter (`pilean-verso`) from the clone at
that commit, and LeAnTeX at the revision that this commit of PILean pins. The next `lake build`
fetches the commit from the clone into `.lake/packages`; it never builds in the clone, and it sees
only what is committed there. The file is not tracked, so each worktree has its own.
-/

open Lean System

/-- Where Lake looks for entries that replace those of the manifest. -/
def overrides : FilePath := ".lake" / "package-overrides.json"

/-- The output of `git` in the folder `repo`, or its error. -/
def git (repo : FilePath) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "git", args := #["-C", repo.toString] ++ args }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"git {" ".intercalate args.toList} in {repo}: {out.stderr.trimAscii}"
  return out.stdout.trimAscii.toString

/-- The entries of a manifest. -/
def packages (manifest : String) : Except String (Array Json) := do
  (← Json.parse manifest).getObjValAs? (Array Json) "packages"

/-- The name of a manifest entry, without the quotes `«»` that Lake writes around some names. -/
def nameOf (entry : Json) : String :=
  ((entry.getObjValAs? String "name").toOption.getD "").replace "«" "" |>.replace "»" ""

/-- The entry named `name` among `entries`, the entries of the manifest `manifest`. -/
def find (entries : Array Json) (name manifest : String) : IO Json :=
  match entries.find? (nameOf · == name) with
  | some e => return e
  | none => throw <| IO.userError s!"no package {name} in {manifest}"

/-- A manifest entry, from the repository `url` at the commit `rev`. -/
def pointAt (entry : Json) (url rev : String) : Json :=
  ((entry.setObjVal! "url" url).setObjVal! "rev" rev).setObjVal! "inputRev" rev

/-- Writes the overrides that take PILean from the clone `clone` at the revision `rev`. -/
def useClone (clone : FilePath) (rev : String) : IO Unit := do
  let repo : FilePath := ← git clone #["rev-parse", "--show-toplevel"]
  let commit ← git repo #["rev-parse", "--verify", s!"{rev}^\{commit}"]
  let ours ← IO.ofExcept (packages (← IO.FS.readFile "lake-manifest.json"))
  let theirs ← IO.ofExcept (packages (← git repo #["show", s!"{commit}:lake-manifest.json"]))
  let mut entries := #[]
  for name in ["pilean", "pilean-verso"] do
    entries := entries.push (pointAt (← find ours name "lake-manifest.json") repo.toString commit)
  let tex ← find theirs "leantex" s!"the lake-manifest.json of PILean {commit}"
  let texUrl ← IO.ofExcept (tex.getObjValAs? String "url")
  let texRev ← IO.ofExcept (tex.getObjValAs? String "rev")
  entries := entries.push (pointAt (← find ours "leantex" "lake-manifest.json") texUrl texRev)
  let version : Json := "1.3.0"
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile overrides
    ((Json.mkObj [("version", version), ("packages", .arr entries)]).pretty.push '\n')
  IO.println s!"PILean {commit} from {repo}, LeAnTeX {texRev}"
  if (← git repo #["status", "--porcelain", "--untracked-files=no"]) != "" then
    IO.println s!"note: {repo} has changes that are not committed; the build does not see them"
  IO.println s!"wrote {overrides}; undo with: lean --run scripts/UsePILean.lean --pinned"

/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  unless ← FilePath.pathExists "lake-manifest.json" do
    IO.eprintln "run this from the root of the repository"
    return 2
  match args with
  | ["--pinned"] =>
    if ← overrides.pathExists then IO.FS.removeFile overrides
    IO.println "PILean at the commit that lakefile.toml pins"
    return 0
  | [clone] => useClone clone "HEAD"; return 0
  | [clone, rev] => useClone clone rev; return 0
  | _ =>
    IO.eprintln "usage: lean --run scripts/UsePILean.lean (CLONE [REVISION] | --pinned)"
    return 2
