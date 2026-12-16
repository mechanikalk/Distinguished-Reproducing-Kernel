import Concise
import Lean

/-! Exact comparison on all numerical inputs. A left index asks for a proof,
    and a right index asks for a list of children. Both use the input code
    as their recursive measure. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option backward.match.sparseCases false
set_option linter.all false

namespace Concise.Accept
open Drk.Logicality.NativeArithmetic
open DecoderRepair (decode25 decode26 decode27 decode28 decode29 decode30 decode31 decode32
  termAll equationAll FormulaAll NProofAll)

universe u_1

def measure (x : PSum Nat Nat) : Nat := PSum.casesOn x (fun n => n) (fun n => n)

def output (x : PSum Nat Nat) : Type :=
  PSum.casesOn x (fun _ => Option TraceProof) (fun _ => Option (List TraceProof))

def stepProof (n : Nat) (rec : ∀ y, measure y < n → output y) : Option TraceProof :=
  if h : n % 7 = 0 then do return .base (← decodeNProof (n / 7))
  else if h : n % 7 = 1 then do
    let e ← decodeEquation (n / 7).unpair.2
    return .closedNotLess (n / 7).unpair.1 e.1 e.2
  else if h : n % 7 = 2 then do
    return .conj (← rec (.inl (n / 7).unpair.1) (decode25 n h))
      (← rec (.inl (n / 7).unpair.2) (decode26 n h))
  else if h : n % 7 = 3 then do
    return .disjLeft (← rec (.inl (n / 7).unpair.1) (decode27 n h))
      (← decodeNFormula (n / 7).unpair.2)
  else if h : n % 7 = 4 then do
    return .disjRight (← decodeNFormula (n / 7).unpair.1)
      (← rec (.inl (n / 7).unpair.2) (decode28 n h))
  else if h : n % 7 = 5 then do
    return .existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
      (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.1)
      (← rec (.inl (n / 7).unpair.2.unpair.2.unpair.2) (decode29 n h))
  else if h : n % 7 = 6 then do
    return .bounded (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
      (← decodeATerm (n / 7).unpair.2.unpair.2.unpair.1)
      (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.2.unpair.1)
      (← rec (.inr (n / 7).unpair.2.unpair.2.unpair.2.unpair.2) (decode30 n h))
  else none

def stepChildren (n : Nat) (rec : ∀ y, measure y < n → output y) : Option (List TraceProof) :=
  if h : n = 0 then some [] else do
    return (← rec (.inl (n - 1).unpair.1) (decode31 n h)) ::
      (← rec (.inr (n - 1).unpair.2) (decode32 n h))

def step (x : PSum Nat Nat) : (∀ y, measure y < measure x → output y) → output x :=
  PSum.casesOn (motive := fun x => (∀ y, measure y < measure x → output y) → output x)
    x stepProof stepChildren

theorem budgets (f g : Nat) :
    (∀ n, n < f → ∀ k : n < g,
      ConstructiveCodecs.decodeTraceProofFuel f n =
        WellFounded.Nat.fix.go (motive := output) measure step g (.inl n) k) ∧
    (∀ n, n < f → ∀ k : n < g,
      ConstructiveCodecs.decodeTraceChildrenFuel f n =
        WellFounded.Nat.fix.go (motive := output) measure step g (.inr n) k) := by
  induction f generalizing g with
  | zero => constructor <;> intro n h <;> exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases g with
    | zero => constructor <;> intro n _ k <;> exact False.elim (Nat.not_lt_zero _ k)
    | succ g =>
      let call (n : Nat) (k : n < g+1) (x : PSum Nat Nat) (hx : measure x < n) :=
        WellFounded.Nat.fix.go (motive := output) measure step g x
          (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ k))
      have proofAt (n : Nat) (h : n < f+1) (k : n < g+1) (y : Nat) (hy : y < n) :
          ConstructiveCodecs.decodeTraceProofFuel f y = call n k (.inl y) hy :=
        (ih g).1 _ (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h)) _
      have listAt (n : Nat) (h : n < f+1) (k : n < g+1) (y : Nat) (hy : y < n) :
          ConstructiveCodecs.decodeTraceChildrenFuel f y = call n k (.inr y) hy :=
        (ih g).2 _ (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h)) _
      constructor
      · intro n h k
        change _ = stepProof n (call n k)
        rw [ConstructiveCodecs.decodeTraceProofFuel]
        unfold stepProof
        by_cases h0 : n % 7 = 0
        · rw [if_pos h0,dif_pos h0,NProofAll]
        rw [if_neg h0,dif_neg h0]
        by_cases h1 : n % 7 = 1
        · rw [if_pos h1,dif_pos h1,equationAll]
        rw [if_neg h1,dif_neg h1]
        by_cases h2 : n % 7 = 2
        · rw [if_pos h2,dif_pos h2,proofAt n h k _ (decode25 n h2),proofAt n h k _ (decode26 n h2)]
        rw [if_neg h2,dif_neg h2]
        by_cases h3 : n % 7 = 3
        · rw [if_pos h3,dif_pos h3,proofAt n h k _ (decode27 n h3),FormulaAll]
        rw [if_neg h3,dif_neg h3]
        by_cases h4 : n % 7 = 4
        · rw [if_pos h4,dif_pos h4,proofAt n h k _ (decode28 n h4),FormulaAll]
        rw [if_neg h4,dif_neg h4]
        by_cases h5 : n % 7 = 5
        · rw [if_pos h5,dif_pos h5,proofAt n h k _ (decode29 n h5),FormulaAll]
        rw [if_neg h5,dif_neg h5]
        by_cases h6 : n % 7 = 6
        · rw [if_pos h6,dif_pos h6,listAt n h k _ (decode30 n h6),termAll,FormulaAll]
        rw [if_neg h6,dif_neg h6]
      · intro n h k
        change _ = stepChildren n (call n k)
        rw [ConstructiveCodecs.decodeTraceChildrenFuel]
        unfold stepChildren
        by_cases h0 : n = 0
        · rw [if_pos h0,dif_pos h0]
        rw [if_neg h0,dif_neg h0,proofAt n h k _ (decode31 n h0),listAt n h k _ (decode32 n h0)]

theorem proofFuel : formerType% Concise.ConstructiveCodecs.decodeTraceProofFuel_eq := by
  intro f n h
  delta Drk.Logicality.NativeArithmetic.decodeTraceProof
    Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual WellFounded.Nat.fix
  exact (budgets f _).1 n h _

theorem proofAll : formerType% Concise.ConstructiveCodecs.decodeTraceProof_eq :=
  fun n => proofFuel (n+1) n (Nat.lt_succ_self n)

theorem listFuel : formerType% Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq := by
  intro f n h
  delta Drk.Logicality.NativeArithmetic.decodeTraceChildren
    Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual WellFounded.Nat.fix
  exact (budgets f _).2 n h _

theorem listAll : formerType% Concise.ConstructiveCodecs.decodeTraceChildren_eq :=
  fun n => listFuel (n+1) n (Nat.lt_succ_self n)

theorem checkAll : formerType% Concise.ConstructiveCodecs.checkTraceProofCode_eq := by
  intro p q
  unfold ConstructiveCodecs.checkTraceProofCode checkTraceProofCode
  rw [proofAll,FormulaAll]
  cases decodeTraceProof p <;> cases decodeNFormula q <;> try rfl
  exact AcceptSupport.checkAgreement _ _

theorem accepted : formerType% Concise.ConstructiveCodecs.accepted_exactly := by
  intro p q
  rw [checkAll]

theorem legacySound : formerType% Concise.ConstructiveCertifiedSoundness.legacy_checked_sound :=
  fun q φ h ρ => ConstructiveCertifiedSoundness.encoded_sound q φ
    ((checkAll q (encodeNFormula φ)).trans h) ρ

theorem legacyWitness : formerType% Concise.ConstructiveWitness.legacy_accepts_encoded := by
  intro p φ
  rw [← checkAll]
  rw [← AcceptSupport.inferAgreement]
  exact ConstructiveWitness.accepted_encoded_structural _ _

/- Translate certificates of the finite checker directly through the
   structural trace calculus, including failed leaves. -/
open CubicCheckerBridge

theorem structural (p : CubicCheckerCore.Proof) :
    ConstructiveTraceChecker.infer (proof p) = (CubicCheckerCore.infer p).map sentence := by
  induction p with
  | refl a => rfl
  | closed a b =>
    have leaf : ConstructiveTreeChecker.checkClosedConstructive (term a,term b) =
        CubicCheckerCore.checkClosed a b := by
      change OptionLeafCore.checkEq (closedValue (term a)) (closedValue (term b)) = _
      rw [term_closedValue_clean,term_closedValue_clean]
      rfl
    change ((if ConstructiveTreeChecker.checkClosedConstructive (term a,term b) then
        some (term a,term b) else none) >>= fun e => some (NFormula.equal e.1 e.2)) =
      (if CubicCheckerCore.checkClosed a b then some (CubicCheckerCore.Formula.equal a b)
       else none).map sentence
    rw [leaf]
    cases CubicCheckerCore.checkClosed a b <;> rfl
  | conj p q hp hq =>
    change (ConstructiveTraceChecker.infer (proof p) >>= fun a =>
      ConstructiveTraceChecker.infer (proof q) >>= fun b => some (NFormula.conj a b)) =
      (CubicCheckerCore.infer p >>= fun a =>
        CubicCheckerCore.infer q >>= fun b => some (CubicCheckerCore.Formula.conj a b)).map sentence
    rw [hp,hq]
    cases CubicCheckerCore.infer p <;> cases CubicCheckerCore.infer q <;> rfl

theorem coreCode : formerType% Concise.ProductSolution.code_accepted := by
  intro p φ h
  apply (legacyWitness (proof p) (sentence φ)).mpr
  rw [← AcceptSupport.inferAgreement,structural]
  have ht : CubicCheckerCore.infer p = some φ := of_decide_eq_true h
  rw [ht]
  rfl

theorem productRead : formerType% Concise.ProductSolution.product_of_accepted := by
  intro α I values p q code h
  have t := legacySound code (ProductSolution.formula p q) h (fun _ => 0)
  exact ProductCertificateCore.product_of_formula I values p q
    ((sentence_meaning_clean (fun _ => 0) (ProductCertificateCore.formulaFor p q)).mp t)

theorem cubicCode : formerType% Concise.CubicCertificate.certificateCode_accepted := by
  have h := coreCode _ _ CubicCheckerCore.certificate_accepted
  unfold ProductSolution.code at h
  rw [certificate_translation_clean,formula_translation_clean] at h
  exact h

theorem cubicFromCore : formerType% Concise.CubicCheckerBridge.certificateCode_accepted_from_core :=
  cubicCode

theorem powerCode : formerType% Concise.PowerCertificateSemantics.code_accepted :=
  fun n => coreCode _ _ (PowerCertificateCore.accepted n)

theorem projectionCode : formerType% Concise.ProjectionSolution.code_accepted :=
  coreCode _ _ ProjectionCoefficientCore.accepted

theorem projectorCode : formerType% Concise.ProjectorCertificateSemantics.code_accepted :=
  coreCode _ _ ProjectorCertificateCore.accepted

theorem codeIncidence : formerType% Concise.IncidenceSolution.jointCode_accepted :=
  coreCode _ _ IncidenceSolution.jointCore_accepted

theorem codeSignedIncidence : formerType% Concise.SignedIncidenceSolution.jointCode_accepted :=
  coreCode _ _ SignedIncidenceSolution.jointCore_accepted

theorem codeFieldIncidence : formerType% Concise.FieldIncidenceSolution.jointCode_accepted :=
  coreCode _ _ FieldIncidenceSolution.jointCore_accepted

theorem codeProduct : formerType% Concise.ProductSolution.jointCode_accepted :=
  coreCode _ _ ProductSolution.jointCore_accepted

open CompatibleCertificate (Expr bit)

theorem bits (a b : Expr) (h : ∀ i, bit a i = bit b i) :
    checkTraceProofCode (CompatibleCertificate.code a b)
      (encodeNFormula (CompatibleCertificate.equalityFormula a b)) = true := by
  apply (legacyWitness (CompatibleCertificate.certificate a b) _).mpr
  rw [← AcceptSupport.inferAgreement]
  unfold CompatibleCertificate.certificate
  rw [ConstructiveTraceChecker.infer_base,TypeRepair.number]
  exact TypeRepair.conjStep (TypeRepair.atom a b ⟨0, by decide⟩ (h _))
    (TypeRepair.conjStep (TypeRepair.atom a b ⟨1, by decide⟩ (h _))
      (TypeRepair.atom a b ⟨2, by decide⟩ (h _)))

theorem distribute : formerType% Concise.CompatibleCertificate.distributivity_accepted := by
  intro a b c
  apply bits
  intro i
  change (bit a i && (bit b i || bit c i)) = ((bit a i && bit b i) || (bit a i && bit c i))
  cases bit a i <;> cases bit b i <;> cases bit c i <;> rfl

theorem dual : formerType% Concise.CompatibleCertificate.dual_distributivity_accepted := by
  intro a b c
  apply bits
  intro i
  change (bit a i || (bit b i && bit c i)) = ((bit a i || bit b i) && (bit a i || bit c i))
  cases bit a i <;> cases bit b i <;> cases bit c i <;> rfl

end Concise.Accept
