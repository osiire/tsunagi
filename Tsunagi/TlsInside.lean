module
public import Tsunagi.Tls
/-! Takes the OpenSSL that comes with Lean and is in the program, so that it runs on a computer without one. But then nobody
can mend it from outside: if a flaw is found in it, this needs a new Lean, and all such programs must be made anew. -/

public section
namespace Tsunagi.tls

/-- That this is named here brings it into the program, see `tls.c`. -/
@[extern "tsunagi_tls_inside"] opaque inside (n : UInt32) : UInt32
@[noinline] def isInside : Bool := inside 1 == 1

end Tsunagi.tls
