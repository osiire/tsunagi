module
/-! Brings `tls.c` into a program. Not part of `import Tsunagi`. -/

public section
namespace Tsunagi.Linux

/-- Which OpenSSL was found when the program began, or nothing. It stays the same. -/
@[extern "tsunagi_tls_version"] opaque opensslVersion (which : UInt32) : String
/-- That this is named here brings `tls.c` into the program, also if nobody asks for the version. -/
@[noinline] def hasOpenssl : Bool := opensslVersion 0 != ""

end Tsunagi.Linux
