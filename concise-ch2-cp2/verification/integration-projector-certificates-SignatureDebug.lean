import Lean
import Concise.ProjectorCertificateSolution
import Concise.TraceProjectors
import Concise.ProjectorCertificateSolutionDraft
import Concise.TraceProjectorDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorCertificateSignatures

def renameName (n : Name) : Name :=
  let n := n.replacePrefix `Concise.ProjectorCertificateCoreDraft `Concise.ProjectorCertificateCore
  let n := n.replacePrefix `Concise.ProjectorCertificateSemanticsDraft `Concise.ProjectorCertificateSemantics
  let n := n.replacePrefix `Concise.ProjectorCertificateSolutionDraft `Concise.ProjectorCertificateSolution
  n.replacePrefix `Concise.TraceProjectorDraft `Concise.TraceProjectors

def renameType (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renameName n) us)
    | _ => none) e

run_cmd do
  let env ← getEnv
  let a := env.checked.get.find! `Concise.TraceProjectorDraft.dualRow_dot
  let b := env.checked.get.find! `Concise.TraceProjectors.dualRow_dot
  logInfo m!"OLD {repr (renameType a.type)}"
  logInfo m!"NEW {repr b.type}"
end ProjectorCertificateSignatures
