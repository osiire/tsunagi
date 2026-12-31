import Lake
open Lake DSL System

package tsunagi where
  version := v!"0.4.0"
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
