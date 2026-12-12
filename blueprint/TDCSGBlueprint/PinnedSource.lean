/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import VersoManual

/-!
# Links to a dependency's sources at its pinned revision

`{pinnedSource "VersoBlueprint"}[text]` links `text` to the source tree of the package
`VersoBlueprint` on GitHub at the revision that `lake-manifest.json` pins for it
(`<repository>/tree/<commit>`, followed by the package's folder when it is not the repository's
root). The site is built from exactly that revision, so the link shows the files, and their
headers, that went into it. The manifest is the nearest `lake-manifest.json` above the chapter's
source file, read when the chapter is elaborated; a package missing from it, or not a Git
dependency on GitHub pinned to a full commit hash, is an error.
-/

namespace TDCSGBlueprint.PinnedSource

open Lean Elab Verso Doc Elab ArgParse

/-- The argument of `pinnedSource`: the name of a package as `lake-manifest.json` records it. -/
structure PinnedSourceArgs where
  /-- The package's name. -/
  package : String

instance {m} [Monad m] [MonadError m] : FromArgs PinnedSourceArgs m where
  fromArgs := PinnedSourceArgs.mk <$> .positional `package (ValDesc.string.as "package name")

/-- The address of the source tree of `package` at the revision that `manifest`, the text of a
`lake-manifest.json`, pins for it. -/
def treeUrl (manifest package : String) : Except String String := do
  let json ← Json.parse manifest
  let packages ← json.getObjValAs? (Array Json) "packages"
  let some entry := packages.find? fun p ↦ (p.getObjValAs? String "name").toOption == some package
    | throw s!"lake-manifest.json has no package {package}"
  let url ← entry.getObjValAs? String "url"
  let rev ← entry.getObjValAs? String "rev"
  let url := if url.endsWith ".git" then (url.dropEnd 4).toString else url
  unless url.startsWith "https://github.com/" do
    throw s!"the package {package} is not a Git dependency on GitHub: {url}"
  unless rev.length == 40 && rev.all fun c ↦ c.isDigit || ('a' ≤ c && c ≤ 'f') do
    throw s!"the package {package} is not pinned to a full commit hash: {rev}"
  let dir := match entry.getObjValAs? String "subDir" with
    | .ok d => if d.isEmpty then "" else "/" ++ d
    | .error _ => ""
  return s!"{url}/tree/{rev}{dir}"

/-- The nearest `lake-manifest.json` in `dir` or a folder above it. -/
partial def findManifest (dir : System.FilePath) : IO (Option System.FilePath) := do
  let file := dir / "lake-manifest.json"
  if ← file.pathExists then return some file
  match dir.parent with
  | some up => if up == dir then return none else findManifest up
  | none => return none

end TDCSGBlueprint.PinnedSource

open Lean Elab Verso Doc Elab in
/-- `{pinnedSource "package"}[text]` links `text` to the sources of a dependency at the revision
that `lake-manifest.json` pins for it (`TDCSGBlueprint.PinnedSource`). -/
@[role]
def pinnedSource : RoleExpanderOf TDCSGBlueprint.PinnedSource.PinnedSourceArgs
  | { package }, contents => do
    let source ← IO.FS.realPath (← getFileName)
    let some manifest ← TDCSGBlueprint.PinnedSource.findManifest (source.parent.getD ".")
      | throwError "pinnedSource: no lake-manifest.json in a folder above {source}"
    match TDCSGBlueprint.PinnedSource.treeUrl (← IO.FS.readFile manifest) package with
    | .error e => throwError "pinnedSource: {e}"
    | .ok url =>
      let content ← contents.mapM elabInline
      ``(Verso.Doc.Inline.link #[$content,*] $(quote url))
