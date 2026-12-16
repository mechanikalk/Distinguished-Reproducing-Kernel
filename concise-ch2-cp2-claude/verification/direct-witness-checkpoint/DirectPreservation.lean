import Lean
import TraceRoundtrip
import Concise.ConstructiveWitness
set_option maxHeartbeats 0
open Lean Elab Command

def mapDirectName (n : Name) : Name :=
  ((n.toString.replace "Concise.WitnessRoundtripDraft." "Concise.ConstructiveWitness.").replace
    "Concise.RoundtripReductionDraft." "Concise.ConstructiveRoundtrip.").toName

partial def normalizeDirect : Expr → Expr
  | .const n ls => .const (mapDirectName n) ls
  | .mdata _ b => normalizeDirect b
  | .app f a => .app (normalizeDirect f) (normalizeDirect a)
  | .lam _ t b bi => .lam .anonymous (normalizeDirect t) (normalizeDirect b) bi
  | .forallE _ t b bi => .forallE .anonymous (normalizeDirect t) (normalizeDirect b) bi
  | .letE _ t v b nd => .letE .anonymous (normalizeDirect t) (normalizeDirect v) (normalizeDirect b) nd
  | .proj t i b => .proj (mapDirectName t) i (normalizeDirect b)
  | e => e

run_cmd do
  let env ← getEnv
  let names := #[`Concise.WitnessRoundtripDraft.decodeAProofFuel_encode,
    `Concise.WitnessRoundtripDraft.decodeAProof_encode, `Concise.WitnessRoundtripDraft.decodeNProofFuel_encode,
    `Concise.WitnessRoundtripDraft.decodeNProof_encode, `Concise.WitnessRoundtripDraft.decodeTraceProofFuel_encode,
    `Concise.WitnessRoundtripDraft.decodeTraceChildrenFuel_encode, `Concise.WitnessRoundtripDraft.decode_encoded,
    `Concise.WitnessRoundtripDraft.decode_children_encoded, `Concise.WitnessRoundtripDraft.check_encoded,
    `Concise.WitnessRoundtripDraft.accepted_encoded_structural]
  let mut rows : Array Json := #[]
  for n in names do
    let dest := mapDirectName n
    let some a := env.checked.get.find? n | throwError "Missing draft {n}"
    let some b := env.checked.get.find? dest | throwError "Missing candidate {dest}"
    unless normalizeDirect a.type == normalizeDirect b.type do throwError "Direct type changed {dest}"
    unless a.levelParams == b.levelParams do throwError "Direct universes changed {dest}"
    let some av := a.value? | throwError "Missing draft body {n}"
    let some bv := b.value? | throwError "Missing candidate body {dest}"
    unless normalizeDirect av == normalizeDirect bv do throwError "Direct proof structure changed {dest}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Direct candidate axes {dest}: {ax}"
    rows := rows.push (Json.mkObj [("draft",toJson n.toString),("candidate",toJson dest.toString),
      ("type_and_body_equal_modulo_namespace_bound_variable_names_and_metadata",toJson true),
      ("universes_exact",toJson true),("axioms",toJson (ax.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2WitnessRoundtrip/Candidate/direct-preservation.json" (Json.arr rows).pretty
  logInfo "Preserved ten direct theorem types/bodies modulo stated normalization, universes exact, all axes empty"
