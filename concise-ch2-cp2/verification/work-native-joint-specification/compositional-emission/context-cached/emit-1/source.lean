import NativeJointSpecificationLiteral
import NativeJointStructuralChecker
import NativeJointSentence
import Lean

/-! Untrusted data serialization of an existing raw certificate. The output is
plain constructor data, with no acceptance theorem and no target-specific rule.
A separate kernel check against the original sentence is mandatory. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeJointCompositionalEmission
open Concise
abbrev Rendered := String × Nat

def atom (s : String) : Rendered := (s,1)
def app (name : String) (args : List Rendered) : Rendered :=
  ("(" ++ name ++ String.join (args.map (fun r => " " ++ r.1)) ++ ")",
    1 + args.foldl (fun n r => n+r.2) 0)
def list (xs : List Rendered) : Rendered :=
  ("[" ++ String.intercalate ", " (xs.map Prod.fst) ++ "]",
    1 + xs.foldl (fun n r => n+r.2) 0)
def natural (n : Nat) : Rendered := atom (toString n)

def ty : NativeJointSyntax.Ty → Rendered
  | .scalar => atom ".scalar"
  | .boolean => atom ".boolean"
  | .index => atom ".index"
  | .prod a b => app ".prod" [ty a,ty b]
  | .arrow a b => app ".arrow" [ty a,ty b]
  | .list a => app ".list" [ty a]

def term : NativeJointSyntax.Term → Rendered
  | .bound n => app ".bound" [natural n]
  | .free n => app ".free" [natural n]
  | .zero => atom ".zero"
  | .one => atom ".one"
  | .boolean b => app ".boolean" [atom (toString b)]
  | .neg t => app ".neg" [term t]
  | .add a b => app ".add" [term a,term b]
  | .mul a b => app ".mul" [term a,term b]
  | .inv t => app ".inv" [term t]
  | .star t => app ".star" [term t]
  | .pair a b => app ".pair" [term a,term b]
  | .fst t => app ".fst" [term t]
  | .snd t => app ".snd" [term t]
  | .lam a b => app ".lam" [ty a,term b]
  | .app f t => app ".app" [term f,term t]
  | .nil a => app ".nil" [ty a]
  | .cons a b => app ".cons" [term a,term b]
  | .map a b => app ".map" [term a,term b]
  | .sum a b => app ".sum" [term a,term b]
  | .ite c a b => app ".ite" [term c,term a,term b]

def formula : NativeJointSyntax.Formula → Rendered
  | .truth => atom ".truth"
  | .falsity => atom ".falsity"
  | .eq s t => app ".eq" [term s,term t]
  | .conj p q => app ".conj" [formula p,formula q]
  | .imp p q => app ".imp" [formula p,formula q]
  | .all a p => app ".all" [ty a,formula p]
  | .ex a p => app ".ex" [ty a,formula p]

def arithmeticTerm : NativeGeometryCore.Term → Rendered
  | .var n => app ".var" [natural n]
  | .zero => atom ".zero"
  | .one => atom ".one"
  | .neg t => app ".neg" [arithmeticTerm t]
  | .add a b => app ".add" [arithmeticTerm a,arithmeticTerm b]
  | .mul a b => app ".mul" [arithmeticTerm a,arithmeticTerm b]
  | .inv t => app ".inv" [arithmeticTerm t]
  | .conj t => app ".conj" [arithmeticTerm t]

def arithmeticProof : NativeEqualityCore.Proof → Rendered
  | .premise n => app ".premise" [natural n]
  | .ideal a b ms => app ".ideal" [arithmeticTerm a,arithmeticTerm b,list (ms.map arithmeticTerm)]
  | .refl t => app ".refl" [arithmeticTerm t]
  | .symm p => app ".symm" [arithmeticProof p]
  | .trans p q => app ".trans" [arithmeticProof p,arithmeticProof q]
  | .neg p => app ".neg" [arithmeticProof p]
  | .add p q => app ".add" [arithmeticProof p,arithmeticProof q]
  | .mul p q => app ".mul" [arithmeticProof p,arithmeticProof q]
  | .inv p => app ".inv" [arithmeticProof p]
  | .conj p => app ".conj" [arithmeticProof p]

def scalarRule (r : NativeJointScalarReflectionCore.RuleCode) : Rendered :=
  app "Concise.NativeJointScalarReflectionCore.RuleCode.mk"
    [list (r.atoms.map term),list (r.equationIndices.map natural),list (r.guardIndices.map natural),
      arithmeticProof r.proof,term r.left,term r.right]

def normalizationRule : NativeJointNormalizationInference.RuleCode → Rendered
  | .termEq passes depth t => app ".termEq" [natural passes,natural depth,term t]
  | .restoreFormula passes depth p => app ".restoreFormula" [natural passes,natural depth,formula p]
  | .normalizeFormula passes depth p => app ".normalizeFormula" [natural passes,natural depth,formula p]

def computationRule : NativeJointComputationInference.RuleCode → Rendered
  | .mapNil a body => app ".mapNil" [ty a,term body]
  | .mapCons a body head tail => app ".mapCons" [ty a,term body,term head,term tail]
  | .sumNil a body => app ".sumNil" [ty a,term body]
  | .sumCons a body head tail => app ".sumCons" [ty a,term body,term head,term tail]
  | .iteTrue s t => app ".iteTrue" [term s,term t]
  | .iteFalse s t => app ".iteFalse" [term s,term t]
  | .booleanCases p => app ".booleanCases" [formula p]
  | .listInduction a p => app ".listInduction" [ty a,formula p]

def finiteRule : NativeJointFiniteInference.RuleCode → Rendered
  | .sumCongruence a xs left right => app ".sumCongruence" [ty a,term xs,term left,term right]
  | .sumMap a xs body result => app ".sumMap" [ty a,term xs,term body,term result]

def rule : NativeJointSpecificationLiteral.RuleCode → Rendered
  | .inl (.inl r) => app ".inl" [app ".inl" [scalarRule r]]
  | .inl (.inr (.inl r)) => app ".inl" [app ".inr" [app ".inl" [normalizationRule r]]]
  | .inl (.inr (.inr r)) => app ".inl" [app ".inr" [app ".inr" [computationRule r]]]
  | .inr r => app ".inr" [finiteRule r]

def proof (renderRule : RuleCode → Rendered) : NativeJointExtensible.Proof RuleCode → Rendered
  | .hyp n => app ".hyp" [natural n]
  | .truth => atom ".truth"
  | .absurd p => app ".absurd" [proof renderRule p]
  | .conjIntro p q => app ".conjIntro" [proof renderRule p,proof renderRule q]
  | .conjLeft q p => app ".conjLeft" [formula q,proof renderRule p]
  | .conjRight q p => app ".conjRight" [formula q,proof renderRule p]
  | .impIntro p => app ".impIntro" [proof renderRule p]
  | .impElim q p r => app ".impElim" [formula q,proof renderRule p,proof renderRule r]
  | .allIntro p => app ".allIntro" [proof renderRule p]
  | .allElim a q t p => app ".allElim" [ty a,formula q,term t,proof renderRule p]
  | .exIntro t p => app ".exIntro" [term t,proof renderRule p]
  | .exElim a q p r => app ".exElim" [ty a,formula q,proof renderRule p,proof renderRule r]
  | .eqRefl => atom ".eqRefl"
  | .eqSymm p => app ".eqSymm" [proof renderRule p]
  | .eqTrans t p q => app ".eqTrans" [term t,proof renderRule p,proof renderRule q]
  | .eqSubst a q s t p r => app ".eqSubst" [ty a,formula q,term s,term t,proof renderRule p,proof renderRule r]
  | .beta => atom ".beta"
  | .fstPair => atom ".fstPair"
  | .sndPair => atom ".sndPair"
  | .prodExt p q => app ".prodExt" [proof renderRule p,proof renderRule q]
  | .funExt p => app ".funExt" [proof renderRule p]
  | .rule r => app ".rule" [renderRule r]

open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointDerivation (shiftContext)
abbrev RuleCode := NativeJointSpecificationLiteral.RuleCode
abbrev P := NativeJointExtensible.Proof RuleCode
abbrev inferRule := NativeJointRuleUnion.infer
  NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

def renderVar : Var Γ a → Rendered
  | .zero => atom ".zero"
  | .succ v => app ".succ" [renderVar v]

def typedTerm : TypedTerm Γ a → Rendered
  | .bound (a := a) v => app (".bound (a := " ++ (ty a).1 ++ ")") [renderVar v]
  | .zero => atom ".zero"
  | .one => atom ".one"
  | .boolean b => app ".boolean" [atom (toString b)]
  | .neg t => app ".neg" [typedTerm t]
  | .add s t => app ".add" [typedTerm s,typedTerm t]
  | .mul s t => app ".mul" [typedTerm s,typedTerm t]
  | .inv t => app ".inv" [typedTerm t]
  | .star t => app ".star" [typedTerm t]
  | .pair (a := a) (b := b) s t => app (".pair (a := " ++ (ty a).1 ++ ") (b := " ++ (ty b).1 ++ ")") [typedTerm s,typedTerm t]
  | .fst (a := a) (b := b) t => app (".fst (a := " ++ (ty a).1 ++ ") (b := " ++ (ty b).1 ++ ")") [typedTerm t]
  | .snd (a := a) (b := b) t => app (".snd (a := " ++ (ty a).1 ++ ") (b := " ++ (ty b).1 ++ ")") [typedTerm t]
  | .lam (a := a) (b := b) t => app (".lam (a := " ++ (ty a).1 ++ ") (b := " ++ (ty b).1 ++ ")") [typedTerm t]
  | .app (a := a) (b := b) f t => app (".app (a := " ++ (ty a).1 ++ ") (b := " ++ (ty b).1 ++ ")") [typedTerm f,typedTerm t]
  | .nil (a := a) => atom ("(.nil (a := " ++ (ty a).1 ++ "))")
  | .cons (a := a) t ts => app (".cons (a := " ++ (ty a).1 ++ ")") [typedTerm t,typedTerm ts]
  | .map (a := a) (b := b) xs body => app (".map (a := " ++ (ty a).1 ++ ") (b := " ++ (ty b).1 ++ ")") [typedTerm xs,typedTerm body]
  | .sum (a := a) xs body => app (".sum (a := " ++ (ty a).1 ++ ")") [typedTerm xs,typedTerm body]
  | .ite (a := a) c s t => app (".ite (a := " ++ (ty a).1 ++ ")") [typedTerm c,typedTerm s,typedTerm t]

def typedFormula : TypedFormula Γ → Rendered
  | .truth => atom ".truth"
  | .falsity => atom ".falsity"
  | .eq (a := a) s t => app (".eq (a := " ++ (ty a).1 ++ ")") [typedTerm s,typedTerm t]
  | .conj p q => app ".conj" [typedFormula p,typedFormula q]
  | .imp p q => app ".imp" [typedFormula p,typedFormula q]
  | .all a p => app ".all" [ty a,typedFormula p]
  | .ex a p => app ".ex" [ty a,typedFormula p]

structure Entry where
  name : String
  kind : String
  source : String
  deriving Lean.ToJson

structure Node where
  id : Nat
  tag : String
  gamma : String
  delta : String
  target : String
  children : List Nat
  subtreeNodes : Nat
  deriving Lean.ToJson, Inhabited

structure Emission where
  entries : Array Entry := #[]
  nodes : Array Node := #[]
  names : Std.HashMap String String := {}
  dataCount : Nat := 0

abbrev M := StateT Emission (Except String)

def need (message : String) (value : Option α) : M α :=
  match value with
  | some x => pure x
  | none => throw message

def data (type value : String) : M String := do
  let key := type ++ "\n:=\n" ++ value
  let state ← get
  match state.names[key]? with
  | some name => pure name
  | none =>
    let name := "cData" ++ toString state.dataCount
    set { state with
      entries := state.entries.push ⟨name, "data", "def " ++ name ++ " : " ++ type ++ " :=\n  " ++ value ++ "\n"⟩
      names := state.names.insert key name
      dataCount := state.dataCount + 1 }
    pure name

def tyName : Ty → M String
  | .scalar => data "Ty" ".scalar"
  | .boolean => data "Ty" ".boolean"
  | .index => data "Ty" ".index"
  | .prod a b => do
      let a ← tyName a
      let b ← tyName b
      data "Ty" ("(.prod " ++ a ++ " " ++ b ++ ")")
  | .arrow a b => do
      let a ← tyName a
      let b ← tyName b
      data "Ty" ("(.arrow " ++ a ++ " " ++ b ++ ")")
  | .list a => do
      let a ← tyName a
      data "Ty" ("(.list " ++ a ++ ")")

def gammaName (Γ : List Ty) : M String := do
  let names ← Γ.mapM tyName
  data "List Ty" ("[" ++ String.intercalate ", " names ++ "]")

def stringApp (tag : String) (args : List String) : String :=
  (app tag (args.map atom)).1

partial def termNameAt (g : String) (Γ : List Ty) (a : Ty) (t : TypedTerm Γ a) : M String := do
  let tn ← tyName a
  let value ← match t with
  | .bound v => pure (stringApp ".bound" [(renderVar v).1])
  | .zero => pure ".zero"
  | .one => pure ".one"
  | .boolean b => pure (stringApp ".boolean" [toString b])
  | .neg t => do pure (stringApp ".neg" [← termNameAt g Γ .scalar t])
  | .add s t => do pure (stringApp ".add" [← termNameAt g Γ .scalar s,← termNameAt g Γ .scalar t])
  | .mul s t => do pure (stringApp ".mul" [← termNameAt g Γ .scalar s,← termNameAt g Γ .scalar t])
  | .inv t => do pure (stringApp ".inv" [← termNameAt g Γ .scalar t])
  | .star t => do pure (stringApp ".star" [← termNameAt g Γ .scalar t])
  | .pair (a := a) (b := b) s t => do
      pure (stringApp ".pair" [← termNameAt g Γ a s,← termNameAt g Γ b t])
  | .fst (a := a) (b := b) t => do
      pure (stringApp ".fst" [← termNameAt g Γ (.prod a b) t])
  | .snd (a := a) (b := b) t => do
      pure (stringApp ".snd" [← termNameAt g Γ (.prod a b) t])
  | .lam (a := a) (b := b) t => do
      pure (stringApp ".lam" [← termNameAt (← gammaName (a :: Γ)) (a :: Γ) b t])
  | .app (a := a) (b := b) f t => do
      pure (stringApp ".app" [← termNameAt g Γ (.arrow a b) f,← termNameAt g Γ a t])
  | .nil => pure ".nil"
  | .cons (a := a) t ts => do
      pure (stringApp ".cons" [← termNameAt g Γ a t,← termNameAt g Γ (.list a) ts])
  | .map (a := a) (b := b) xs body => do
      pure (stringApp ".map" [← termNameAt g Γ (.list a) xs,← termNameAt (← gammaName (a :: Γ)) (a :: Γ) b body])
  | .sum (a := a) xs body => do
      pure (stringApp ".sum" [← termNameAt g Γ (.list a) xs,← termNameAt (← gammaName (a :: Γ)) (a :: Γ) .scalar body])
  | .ite (a := a) c s t => do
      pure (stringApp ".ite" [← termNameAt g Γ .boolean c,← termNameAt g Γ a s,← termNameAt g Γ a t])
  data ("TypedTerm " ++ g ++ " " ++ tn) value

partial def formulaNameAt (g : String) (Γ : List Ty) (p : TypedFormula Γ) : M String := do
  let value ← match p with
  | .truth => pure ".truth"
  | .falsity => pure ".falsity"
  | .eq (a := a) s t => do
      pure (stringApp ".eq" [← termNameAt g Γ a s,← termNameAt g Γ a t])
  | .conj p q => do
      pure (stringApp ".conj" [← formulaNameAt g Γ p,← formulaNameAt g Γ q])
  | .imp p q => do
      pure (stringApp ".imp" [← formulaNameAt g Γ p,← formulaNameAt g Γ q])
  | .all a p => do
      pure (stringApp ".all" [← tyName a,← formulaNameAt (← gammaName (a :: Γ)) (a :: Γ) p])
  | .ex a p => do
      pure (stringApp ".ex" [← tyName a,← formulaNameAt (← gammaName (a :: Γ)) (a :: Γ) p])
  data ("TypedFormula " ++ g) value


def termName (Γ : List Ty) (a : Ty) (t : TypedTerm Γ a) : M String := do
  termNameAt (← gammaName Γ) Γ a t

def formulaName (Γ : List Ty) (p : TypedFormula Γ) : M String := do
  formulaNameAt (← gammaName Γ) Γ p
def rawSigmaName (Γ : List Ty) (raw : Σ a, TypedTerm Γ a) : M String := do
  let g ← gammaName Γ
  let t ← termName Γ raw.1 raw.2
  data ("Σ a, TypedTerm " ++ g ++ " a") ("⟨" ++ (ty raw.1).1 ++ ", " ++ t ++ "⟩")
def deltaName (Γ : List Ty) (Δ : List (TypedFormula Γ)) : M String := do
  let g ← gammaName Γ
  let names ← Δ.mapM (formulaName Γ)
  data ("List (TypedFormula " ++ g ++ ")") ("[" ++ String.intercalate ", " names ++ "]")
def rawFormulaName (p : Formula) : M String := data "Formula" (formula p).1
def rawTermName (t : Term) : M String := data "Term" (term t).1
def pName (n : Nat) : String := "cProof" ++ toString n
def hName (n : Nat) : String := "cAccepted" ++ toString n
def rflProof : String := "(by rfl)"

def makeNode (tag g delta target expression justification : String) (children : List Nat) : M Nat := do
  let state ← get
  let id := state.nodes.size
  let size := 1 + children.foldl (fun n i => n + state.nodes[i]!.subtreeNodes) 0
  let p := pName id
  let h := hName id
  let node : Node := ⟨id,tag,g,delta,target,children,size⟩
  let decl := "def " ++ p ++ " : P :=\n  " ++ expression ++ "\n"
  let accepted := "theorem " ++ h ++ " : checkTyped inferRule " ++ g ++ " " ++ delta ++
    " " ++ target ++ " " ++ p ++ " = true :=\n  " ++ justification ++ "\n"
  set { state with
    nodes := state.nodes.push node
    entries := (state.entries.push ⟨p,"proof",decl⟩).push ⟨h,"accepted",accepted⟩ }
  pure id

def applied (head : String) (args : List String) : String :=
  "(" ++ head ++ " " ++ String.intercalate " " args ++ ")"
def ctor (tag : String) (args : List String) : String := applied ("." ++ tag) args
def applyLemma (tag g delta : String) (args : List String) : String :=
  applied ("NativeJointStructuralComposition." ++ tag) (["inferRule",g,delta] ++ args)

partial def visit (Γ : List Ty) (Δ : List (TypedFormula Γ)) (p : TypedFormula Γ) (d : P) : M Nat := do
  let g ← gammaName Γ
  let delta ← deltaName Γ Δ
  let target ← formulaName Γ p
  let finish (tag expression justification : String) (children : List Nat) :=
    makeNode tag g delta target expression justification children
  match d with
  | .hyp _ | .truth | .rule _ | .eqRefl | .beta | .fstPair | .sndPair =>
      if !NativeJointStructuralChecker.checkTyped inferRule Γ Δ p d then throw "Rejected leaf"
      let tag := match d with
        | .hyp _ => "hyp" | .truth => "truth" | .rule _ => "rule" | .eqRefl => "eqRefl"
        | .beta => "beta" | .fstPair => "fstPair" | _ => "sndPair"
      finish tag (proof rule d).1 "by decide +kernel" []
  | .absurd d =>
      let c ← visit Γ Δ .falsity d
      finish "absurd" (ctor "absurd" [pName c]) (applyLemma "absurd" g delta [target,pName c,hName c]) [c]
  | .conjIntro dp dq =>
      let .conj a b := p | throw "conjIntro target"
      let ca ← visit Γ Δ a dp
      let cb ← visit Γ Δ b dq
      let aName ← formulaName Γ a
      let bName ← formulaName Γ b
      finish "conjIntro" (ctor "conjIntro" [pName ca,pName cb])
        (applyLemma "conjIntro" g delta [aName,bName,pName ca,pName cb,hName ca,hName cb]) [ca,cb]
  | .conjLeft other d =>
      let q ← need "conjLeft other" (elaborateFormula Γ other)
      let c ← visit Γ Δ (.conj p q) d
      let qn ← formulaName Γ q
      let otherName ← rawFormulaName other
      finish "conjLeft" (ctor "conjLeft" [otherName,pName c])
        (applyLemma "conjLeft" g delta [target,qn,otherName,pName c,rflProof,hName c]) [c]
  | .conjRight other d =>
      let q ← need "conjRight other" (elaborateFormula Γ other)
      let c ← visit Γ Δ (.conj q p) d
      let qn ← formulaName Γ q
      let otherName ← rawFormulaName other
      finish "conjRight" (ctor "conjRight" [otherName,pName c])
        (applyLemma "conjRight" g delta [target,qn,otherName,pName c,rflProof,hName c]) [c]
  | .impIntro d =>
      let .imp a b := p | throw "impIntro target"
      let c ← visit Γ (a :: Δ) b d
      let an ← formulaName Γ a
      let bn ← formulaName Γ b
      finish "impIntro" (ctor "impIntro" [pName c]) (applyLemma "impIntro" g delta [an,bn,pName c,hName c]) [c]
  | .impElim premise di dp =>
      let q ← need "impElim premise" (elaborateFormula Γ premise)
      let ci ← visit Γ Δ (.imp q p) di
      let cp ← visit Γ Δ q dp
      let qn ← formulaName Γ q
      let rn ← rawFormulaName premise
      finish "impElim" (ctor "impElim" [rn,pName ci,pName cp])
        (applyLemma "impElim" g delta [target,qn,rn,pName ci,pName cp,rflProof,hName ci,hName cp]) [ci,cp]
  | .allIntro d =>
      let .all a body := p | throw "allIntro target"
      let c ← visit (a :: Γ) (shiftContext Δ) body d
      let bn ← formulaName (a :: Γ) body
      finish "allIntro" (ctor "allIntro" [pName c])
        (applyLemma "allIntro" g delta [(ty a).1,bn,pName c,hName c]) [c]
  | .allElim a body argument d =>
      let q ← need "allElim body" (elaborateFormula (a :: Γ) body)
      let raw ← need "allElim argument" (elaborate Γ argument)
      let t ← need "allElim expect" (expect a raw)
      let c ← visit Γ Δ (.all a q) d
      let qn ← formulaName (a :: Γ) q
      let rn ← rawSigmaName Γ raw
      let tn ← termName Γ a t
      let bn ← rawFormulaName body
      let an ← rawTermName argument
      finish "allElim" (ctor "allElim" [(ty a).1,bn,an,pName c])
        (applyLemma "allElim" g delta [(ty a).1,bn,an,target,qn,rn,tn,pName c,rflProof,rflProof,rflProof,hName c,rflProof]) [c]
  | .exIntro argument d =>
      let .ex a body := p | throw "exIntro target"
      let raw ← need "exIntro argument" (elaborate Γ argument)
      let t ← need "exIntro expect" (expect a raw)
      let c ← visit Γ Δ (substFormula (single t) body) d
      let bn ← formulaName (a :: Γ) body
      let an ← rawTermName argument
      let rn ← rawSigmaName Γ raw
      let tn ← termName Γ a t
      finish "exIntro" (ctor "exIntro" [an,pName c])
        (applyLemma "exIntro" g delta [(ty a).1,bn,an,rn,tn,pName c,rflProof,rflProof,hName c]) [c]
  | .exElim a body de db =>
      let q ← need "exElim body" (elaborateFormula (a :: Γ) body)
      let ce ← visit Γ Δ (.ex a q) de
      let cb ← visit (a :: Γ) (q :: shiftContext Δ) (renameFormula (fun v => .succ v) p) db
      let bn ← rawFormulaName body
      let qn ← formulaName (a :: Γ) q
      finish "exElim" (ctor "exElim" [(ty a).1,bn,pName ce,pName cb])
        (applyLemma "exElim" g delta [(ty a).1,bn,qn,target,pName ce,pName cb,rflProof,hName ce,hName cb]) [ce,cb]
  | .eqSymm d =>
      let .eq (a := a) s t := p | throw "eqSymm target"
      let c ← visit Γ Δ (.eq t s) d
      let sn ← termName Γ a s
      let tn ← termName Γ a t
      finish "eqSymm" (ctor "eqSymm" [pName c]) (applyLemma "eqSymm" g delta [sn,tn,pName c,hName c]) [c]
  | .eqTrans middle ds dt =>
      let .eq (a := a) s t := p | throw "eqTrans target"
      let raw ← need "eqTrans middle" (elaborate Γ middle)
      let m ← need "eqTrans expect" (expect a raw)
      let cs ← visit Γ Δ (.eq s m) ds
      let ct ← visit Γ Δ (.eq m t) dt
      let sn ← termName Γ a s
      let tn ← termName Γ a t
      let mn ← termName Γ a m
      let rn ← rawSigmaName Γ raw
      let middleName ← rawTermName middle
      finish "eqTrans" (ctor "eqTrans" [middleName,pName cs,pName ct])
        (applyLemma "eqTrans" g delta [(ty a).1,sn,tn,mn,middleName,rn,pName cs,pName ct,rflProof,rflProof,hName cs,hName ct]) [cs,ct]
  | .eqSubst a body left right de dp =>
      let q ← need "eqSubst body" (elaborateFormula (a :: Γ) body)
      let rawS ← need "eqSubst left" (elaborate Γ left)
      let rawT ← need "eqSubst right" (elaborate Γ right)
      let s ← need "eqSubst expect left" (expect a rawS)
      let t ← need "eqSubst expect right" (expect a rawT)
      let ce ← visit Γ Δ (.eq s t) de
      let cp ← visit Γ Δ (substFormula (single s) q) dp
      let bn ← rawFormulaName body
      let ln ← rawTermName left
      let rn ← rawTermName right
      let qn ← formulaName (a :: Γ) q
      let rsn ← rawSigmaName Γ rawS
      let rtn ← rawSigmaName Γ rawT
      let sn ← termName Γ a s
      let tn ← termName Γ a t
      finish "eqSubst" (ctor "eqSubst" [(ty a).1,bn,ln,rn,pName ce,pName cp])
        (applyLemma "eqSubst" g delta [(ty a).1,bn,ln,rn,target,qn,rsn,rtn,sn,tn,pName ce,pName cp,
          rflProof,rflProof,rflProof,rflProof,rflProof,hName ce,hName cp,rflProof]) [ce,cp]
  | .prodExt ds dt =>
      let .eq (a := .prod a b) s t := p | throw "prodExt target"
      let cs ← visit Γ Δ (.eq (.fst s) (.fst t)) ds
      let ct ← visit Γ Δ (.eq (.snd s) (.snd t)) dt
      let sn ← termName Γ (.prod a b) s
      let tn ← termName Γ (.prod a b) t
      finish "prodExt" (ctor "prodExt" [pName cs,pName ct])
        (applyLemma "prodExt" g delta [sn,tn,pName cs,pName ct,hName cs,hName ct]) [cs,ct]
  | .funExt d =>
      let .eq (a := .arrow a b) s t := p | throw "funExt target"
      let childTarget := TypedFormula.eq (.app (renameTerm (fun v => .succ v) s) (.bound .zero))
        (.app (renameTerm (fun v => .succ v) t) (.bound .zero))
      let c ← visit (a :: Γ) (shiftContext Δ) childTarget d
      let sn ← termName Γ (.arrow a b) s
      let tn ← termName Γ (.arrow a b) t
      finish "funExt" (ctor "funExt" [pName c]) (applyLemma "funExt" g delta [sn,tn,pName c,hName c]) [c]

#eval do
  let some target := elaborateFormula [] NativeJointSentence.sentence
    | throw (IO.userError "Original sentence does not elaborate")
  let output := visit [] [] target NativeJointSpecificationLiteral.certificate |>.run {}
  let (root,state) ← match output with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let report := Lean.Json.mkObj [
    ("scope",Lean.toJson "Untrusted exact literal traversal. Generated theorems are unverified until separately compiled. Root identity and original target elaboration require independent kernel proofs."),
    ("root",Lean.toJson root),("data_count",Lean.toJson state.dataCount),
    ("nodes",Lean.toJson state.nodes),("entries",Lean.toJson state.entries)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/compositional-emission/context-cached/emission-raw.json" report.pretty
  IO.println s!"Emitted {state.nodes.size} proof nodes and {state.dataCount} shared data declarations; root {root}."

end NativeJointCompositionalEmission
