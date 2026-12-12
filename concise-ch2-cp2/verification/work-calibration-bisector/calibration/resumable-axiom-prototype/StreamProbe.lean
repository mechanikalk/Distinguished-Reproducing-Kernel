import Lean
open Lean Elab Command in
run_cmd do
  let out ← IO.FS.Handle.mk "/dev/stdout" .write
  out.putStrLn "DIRECT_FIRST"
  out.flush
  IO.sleep 4000
  out.putStrLn "DIRECT_SECOND"
  out.flush
