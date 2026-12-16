import Lean
import Drk.Papers.Logicality.TraceProofCoding
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let names : Array Name := #[`Drk.Logicality.NativeArithmetic.closedValue, `Drk.Logicality.NativeArithmetic.substituteA, `Drk.Logicality.NativeArithmetic.substituteEquation, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosed._sparseCasesOn_1, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1, `Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_1, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.encodeATerm, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.encodeNFormula, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.instDecidableEqATerm, `Drk.Logicality.NativeArithmetic.instDecidableEqNFormula, `Nat.pair, `Nat.unpair, `Nat.unpair_left_le, `Nat.unpair_right_le]
  let mut rows : Array Json := #[]
  for n in names do
    let axs ← collectAxioms n
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2CheckerFoundations/builtin-inherited.json" (Json.arr rows).pretty
  logInfo m!"Compared input: {rows.size} builtin axiom reports"
