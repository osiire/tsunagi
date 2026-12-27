module
public import Tsunagi
public import Plugin.Generate
/-! `protoc-gen-tsunagi`: `protoc` starts it for `--tsunagi_out=DIRECTORY`, sends what it has read, and writes the files that come back. -/

public section
open Tsunagi

tsu function nothing -> ok (all : bytes) := ok .empty
tsu function add (all : bytes, data : bytes) -> ok (all : bytes) := ok (all ++ data)
tsu function answer (all : bytes) -> ok (data : bytes) := ok (plugin.answer all)

tsu main
  nothing
  openInput input=conn
    | err => exit status=1
  repeat
    receive most=65536
      | got => add; continue
      | eof => break
      | err => close it=conn; exit status=1
      | again =>
        after seconds=60
        waitRead
          | ready => continue
          | timeout | err => close it=conn; exit status=1
  close it=conn
  answer
  write data=data
    | err => exit status=1
  exit status=0
