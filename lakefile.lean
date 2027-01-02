import Lake
open Lake DSL System

package tsunagi where
  version := v!"0.5.0"
  description := "Programs for Linux whose dealings with the kernel are checked: nothing open is forgotten, and every answer is handled"
  keywords := #["linux", "networking", "verification", "dsl"]
  license := "Apache-2.0"
  platformIndependent := false

@[default_target]
lean_lib Tsunagi where
  globs := #[.andSubmodules `Tsunagi]

target sys.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "Tsunagi" / "Linux" / "sys.c")
  buildO (pkg.buildDir / "sys.o") src #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-Wall"]

target runtime.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "Tsunagi" / "Linux" / "runtime.c")
  buildO (pkg.buildDir / "runtime.o") src #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-Wall"]

target tls.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "Tsunagi" / "Linux" / "tls.c")
  buildO (pkg.buildDir / "tls.o") src #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-Wall"]

/-- The OpenSSL that comes with Lean, for `Tsunagi.TlsInside`. -/
target inside.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "Tsunagi" / "Linux" / "tls.c")
  buildO (pkg.buildDir / "inside.o") src #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-Wall", "-DINSIDE"]

extern_lib tsunagi_sys pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "tsunagi_sys") #[← sys.o.fetch, ← runtime.o.fetch, ← tls.o.fetch, ← inside.o.fetch]

/-- The tsu compiler: writes the C of a program for a release. Only built when something asks for the facet `boost`. -/
lean_exe «tsunagi-boost» where
  root := `Tsunagi.Boost.Main
  supportInterpreter := true

/-- A program as it is released: `lake build Some.Main:boost` makes `.lake/build/boost/NAME`, with the runtime in `Tsunagi/Boost` in place of the one of Lean. NAME is that of the `lean_exe` with this root. -/
module_facet boost (mod : Module) : FilePath := do
  let some pkg ← findPackageByName? `tsunagi | error "the package `tsunagi` is missing"
  let some tool := pkg.findLeanExe? `«tsunagi-boost» | error "`tsunagi-boost` is missing"
  let name := ((mod.pkg.leanExes.find? (·.root.name == mod.name)).map (·.name.toString (escape := false))).getD mod.name.toString
  let dir := mod.pkg.buildDir / "boost"; let out := dir / name
  let runtime := pkg.dir / "Tsunagi" / "Boost"; let linux := pkg.dir / "Tsunagi" / "Linux"
  let headers ← inputDir runtime true (·.extension == some "h")
  let calls ← inputDir linux true (·.extension == some "c")
  let inside ← inside.o.fetch
  let tool ← tool.exe.fetch
  let self ← mod.elabArts.fetch
  let some straight ← findModule? `Tsunagi.Boost.Straight | error "`Tsunagi.Boost.Straight` is missing"
  let straight ← straight.elabArts.fetch
  -- All files that it stands on, as what it is made of is also in the bodies of functions, which those that take them do not show.
  let others ← (← mod.transImports.fetch).bindM fun l => return Job.mixArray (← l.mapM fun m => m.elabArts.fetch)
  let before := ((((headers.mix calls).mix self).mix others).mix straight)
  before.bindM fun _ => inside.bindM fun inside => tool.mapM fun tool => do
    addPlatformTrace
    let flags := #["-O2", "-ffp-contract=off", "-fno-strict-aliasing", "-pthread", "-w"]
    addPureTrace flags "flags"
    buildFileUnlessUpToDate' out do
      let c := dir / s!"{name}.c"
      proc (quiet := true) { cmd := tool.toString, args := #[mod.name.toString, mod.leanFile.toString, c.toString, (dir / s!"{name}.work").toString], env := ← getAugmentedEnv }
      let own := if ((← IO.FS.readFile c).splitOn "#define WITH_TLS_INSIDE").length > 1 then #[inside.toString, "-l:libssl.a", "-l:libcrypto.a"] else #[]
      proc (quiet := true) { cmd := "cc", args := flags ++ #["-o", out.toString, c.toString, "-I", runtime.toString, "-I", linux.toString, "-L", ((← getLeanSysroot) / "lib").toString] ++ own ++ #["-l:libgmp.a", "-lm"] }
    return out

/-- All programs of a package as they are released: `lake build :boost`. -/
package_facet boost (pkg : Package) : Unit := do
  return Job.mixArray (← pkg.leanExes.mapM fun exe => exe.root.facet `boost |>.fetch)
