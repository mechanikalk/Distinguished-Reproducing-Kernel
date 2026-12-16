import NativeJointExtensibleChecker

/-! Generic raw proof builders. They introduce no inference rule: the complete
resulting proof is checked again in its actual context. Specialization fails
explicitly on malformed syntax, types, or a missing universal quantifier. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointCertificateBuilders
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution NativeJointExtensible

def mapRule (f : A → B) : Proof A → Proof B
  | .hyp n => .hyp n
  | .truth => .truth
  | .absurd p => .absurd (mapRule f p)
  | .conjIntro p q => .conjIntro (mapRule f p) (mapRule f q)
  | .conjLeft q p => .conjLeft q (mapRule f p)
  | .conjRight q p => .conjRight q (mapRule f p)
  | .impIntro p => .impIntro (mapRule f p)
  | .impElim q p r => .impElim q (mapRule f p) (mapRule f r)
  | .allIntro p => .allIntro (mapRule f p)
  | .allElim a q t p => .allElim a q t (mapRule f p)
  | .exIntro t p => .exIntro t (mapRule f p)
  | .exElim a q p r => .exElim a q (mapRule f p) (mapRule f r)
  | .eqRefl => .eqRefl
  | .eqSymm p => .eqSymm (mapRule f p)
  | .eqTrans t p q => .eqTrans t (mapRule f p) (mapRule f q)
  | .eqSubst a q s t p r => .eqSubst a q s t (mapRule f p) (mapRule f r)
  | .beta => .beta
  | .fstPair => .fstPair
  | .sndPair => .sndPair
  | .prodExt p q => .prodExt (mapRule f p) (mapRule f q)
  | .funExt p => .funExt (mapRule f p)
  | .rule c => .rule (f c)

def instantiate (Γ : List Ty) (a : Ty) (body : Formula) (argument : Term) : Option Formula := do
  let q ← elaborateFormula (a :: Γ) body
  let t ← expect a (← elaborate Γ argument)
  return eraseFormula (substFormula (single t) q)

def specialize (Γ : List Ty) (formula : Formula) (arguments : List Term)
    (proof : Proof A) : Option (Formula × Proof A) :=
  match arguments with
  | [] => some (formula, proof)
  | t :: rest => do
      let .all a body := formula | none
      let next ← instantiate Γ a body t
      specialize Γ next rest (.allElim a body t proof)

end Concise.NativeJointCertificateBuilders
