import Tsunagi.Boost.Steps
/-! The tsu compiler. `tsunagi-boost MODULE SOURCE C WORK`: the C of a program that `tsu main` makes. Lake runs it for the facet `boost`. WORK is a directory for what it needs on the way to say where something is wrong. -/
open Lean
/-- Where a program needs something that there is no C for, or copies a cell, the file is made again with the numbers of its lines in it. -/
unsafe def main (args : List String) : IO UInt32 := do
  let run (module : Name) (act : CoreM Unit) : IO Unit := do
    enableInitializersExecution
    let env ← importModules #[{ module := `Init }, { module := `Tsunagi.Boost.Std }, { module := `Tsunagi.Boost.Straight }, { module }] {} (loadExts := true)
    discard <| act.toIO { fileName := "", fileMap := default, options := {}, maxHeartbeats := 0 } { env }
  initSearchPath (← findSysroot)
  match args with
  | ["tell", source] => run `Marked (Tsunagi.Boost.steps "" source (tell := true)); return 1
  | [module, source, c, work] =>
    IO.FS.createDirAll work
    let marked : System.FilePath := work / "Marked.lean"
    if ← marked.pathExists then IO.FS.removeFile marked
    -- What the compiler counts is only for who works on it.
    if (← IO.getEnv "BOOST_SAYS").isNone then discard <| IO.setStdout (.ofHandle (← IO.FS.Handle.mk "/dev/null" .write))
    try run module.toName (Tsunagi.Boost.steps c source (into := marked)); return 0
    catch e =>
      unless ← marked.pathExists do throw e
      let path := (← IO.getEnv "LEAN_PATH").getD ""
      let env := #[("LEAN_PATH", some s!"{work}:{path}")]
      let made ← IO.Process.output { cmd := ((← findSysroot) / "bin" / "lean").toString, args := #["-o", ((work : System.FilePath) / "Marked.olean").toString, "-i", ((work : System.FilePath) / "Marked.ilean").toString, marked.toString], env }
      let told ← if made.exitCode == 0 then some <$> IO.Process.output { cmd := (← IO.appPath).toString, args := #["tell", source], env } else pure none
      match told with
      | some t => if t.stdout.isEmpty then IO.eprintln s!"error: {source}: {e}" else IO.eprint t.stdout
      | none => IO.eprintln s!"error: {source}: {e}"
      return 1
  | _ => IO.eprintln "tsunagi-boost MODULE SOURCE C WORK"; return 2
