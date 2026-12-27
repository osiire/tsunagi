module
public import Tsunagi.Data.Digits
public import Std.Time.DateTime
/-! Moments and days, with the types of `Std.Time`, which comes with Lean. Only its values and its calculations are used here. What it has to ask
the computer for the time or for its time zone goes past Tsunagi: the time is from `clock`. -/

@[expose] public section
namespace Tsunagi.date
open Std.Time

/-- What a calendar and a clock show in UTC, so many seconds after the beginning of 1970. -/
def utc (seconds : Nat) : PlainDateTime := (DateTime.ofTimestampWithZone (.ofSecondsSinceUnixEpoch (.ofNat seconds)) .UTC).toPlainDateTime
/-- `2026-12-27` -/
def text (year month day : Nat) : String := s!"{digits.padded 4 year}-{digits.padded 2 month}-{digits.padded 2 day}"

end Tsunagi.date
