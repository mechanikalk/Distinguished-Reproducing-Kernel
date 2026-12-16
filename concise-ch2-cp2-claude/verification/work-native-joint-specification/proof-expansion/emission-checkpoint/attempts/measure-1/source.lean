import NativeJointSpecificationProbe
import Lean

/-! Untrusted runtime size measurement only. No acceptance theorem is created,
and no authoritative certificate, target or checker is modified. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeJointProofExpansion
open Concise.NativeJointExtensible
structure Stats where
  nodes : Nat
  depth : Nat
  ruleLeaves : Nat
  deriving Repr

def leaf (rule : Bool := false) : Stats := ⟨1,1,if rule then 1 else 0⟩
def unary (s : Stats) : Stats := ⟨s.nodes+1,s.depth+1,s.ruleLeaves⟩
def binary (s t : Stats) : Stats := ⟨s.nodes+t.nodes+1,max s.depth t.depth+1,s.ruleLeaves+t.ruleLeaves⟩
def measure : Proof RuleCode → Stats
  | .hyp _ | .truth | .eqRefl | .beta | .fstPair | .sndPair => leaf
  | .rule _ => leaf true
  | .absurd p | .conjLeft _ p | .conjRight _ p | .impIntro p | .allIntro p |
      .allElim _ _ _ p | .exIntro _ p | .eqSymm p | .funExt p => unary (measure p)
  | .conjIntro p q | .impElim _ p q | .exElim _ _ p q | .eqTrans _ p q |
      .eqSubst _ _ _ _ p q | .prodExt p q => binary (measure p) (measure q)

#eval do
  let proof := Concise.NativeJointSpecificationCertificate.certificate
  let s := measure proof
  let result := Lean.Json.mkObj [
    ("scope", Lean.toJson "Untrusted runtime measurement of the exact existing root raw Proof; not a kernel acceptance claim."),
    ("logical_proof_nodes",Lean.toJson s.nodes),
    ("logical_proof_depth",Lean.toJson s.depth),
    ("rule_leaves",Lean.toJson s.ruleLeaves),
    ("lean_structural_sizeof_including_payloads",Lean.toJson (sizeOf proof))]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/proof-expansion/size.json" result.pretty
end NativeJointProofExpansion
