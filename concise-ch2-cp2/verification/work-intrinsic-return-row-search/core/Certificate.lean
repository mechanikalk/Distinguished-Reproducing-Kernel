import SearchCore
import ExactChecker

/- The three translations below are copied from Concise/CubicCheckerBridge.lean,
   lines 24–38. The arguments for lines 40–112 are adapted here to the
   constructive trace checker and the register lists of SearchCore. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.CubicCheckerBridge

open Drk.Logicality.NativeArithmetic
open ConstructiveScope ConstructiveTreeChecker ConstructiveTraceChecker

/-- Embed the closed literal/addition terms without changing their syntax. -/
def term : CubicCheckerCore.Term → ATerm
  | .lit n => .lit n
  | .plus a b => .plus (term a) (term b)

/-- The same finite equality/conjunction formula in the inherited language. -/
def sentence : CubicCheckerCore.Formula → NFormula
  | .equal a b => .equal (term a) (term b)
  | .conj a b => .conj (sentence a) (sentence b)

/-- Each core inference rule is an existing rule of the unchanged checker. -/
def proof : CubicCheckerCore.Proof → TraceProof
  | .refl a => .base (.eq (.refl (term a)))
  | .closed a b => .base (.eq (.closed (term a, term b)))
  | .conj p q => .conj (proof p) (proof q)

theorem term_value (ρ : Nat → Nat) (a : CubicCheckerCore.Term) :
    evalNumber ρ (term a) = CubicCheckerCore.evalTerm a := by
  induction a with
  | lit n => rfl
  | plus a b ha hb => exact scCore_congr Nat.add ha hb

theorem term_closed (a : CubicCheckerCore.Term) : termRegisters (term a) = [] := by
  induction a with
  | lit n => rfl
  | plus a b ha hb =>
    exact scCore_congr (fun x y : List Nat => x ++ y) ha hb

theorem term_closedValue (a : CubicCheckerCore.Term) :
    closedValue (term a) = some (CubicCheckerCore.evalTerm a) :=
  (closedValue_of_registers_nil_clean (fun _ => 0) _ (term_closed a)).trans
    (congrArg some (term_value (fun _ => 0) a))

theorem term_injective : Function.Injective term := by
  have litEq {n m : Nat} (h : ATerm.lit n = ATerm.lit m) : n = m := by
    cases h
    rfl
  have plusEq {a b c d : ATerm} (h : ATerm.plus a b = ATerm.plus c d) : a = c ∧ b = d := by
    cases h
    exact ⟨rfl,rfl⟩
  intro a b h
  induction a generalizing b with
  | lit n =>
    cases b with
    | lit m => exact congrArg CubicCheckerCore.Term.lit (litEq h)
    | plus c d => cases h
  | plus a₁ a₂ ha₁ ha₂ =>
    cases b with
    | lit n => cases h
    | plus b₁ b₂ =>
      have e := plusEq h
      exact scCore_congr CubicCheckerCore.Term.plus (ha₁ e.1) (ha₂ e.2)

theorem sentence_injective : Function.Injective sentence := by
  have equalEq {a b c d : ATerm} (h : NFormula.equal a b = NFormula.equal c d) :
      a = c ∧ b = d := by
    cases h
    exact ⟨rfl,rfl⟩
  intro φ ψ h
  induction φ generalizing ψ with
  | equal a b =>
    cases ψ with
    | equal c d =>
      have e := equalEq h
      exact scCore_congr CubicCheckerCore.Formula.equal (term_injective e.1) (term_injective e.2)
    | conj c d => cases h
  | conj a b ha hb =>
    cases ψ with
    | equal c d => cases h
    | conj c d =>
      have e := NFormula.conj.inj h
      exact scCore_congr CubicCheckerCore.Formula.conj (ha e.1) (hb e.2)

theorem sentence_meaning (ρ : Nat → Nat) (φ : CubicCheckerCore.Formula) :
    numberFormula ρ (sentence φ) ↔ CubicCheckerCore.Holds φ := by
  induction φ with
  | equal a b =>
    change evalNumber ρ (term a) = evalNumber ρ (term b) ↔
      CubicCheckerCore.evalTerm a = CubicCheckerCore.evalTerm b
    exact ⟨fun h => (term_value ρ a).symm.trans (h.trans (term_value ρ b)),
      fun h => (term_value ρ a).trans (h.trans (term_value ρ b).symm)⟩
  | conj a b ha hb =>
    exact ⟨fun h => ⟨ha.mp h.1,hb.mp h.2⟩,fun h => ⟨ha.mpr h.1,hb.mpr h.2⟩⟩

theorem sentence_closed (φ : CubicCheckerCore.Formula) :
    formulaRegisters (sentence φ) = [] := by
  induction φ with
  | equal a b =>
    exact scCore_congr (fun x y : List Nat => x ++ y) (term_closed a) (term_closed b)
  | conj a b ha hb =>
    exact scCore_congr (fun x y : List Nat => x ++ y) ha hb

theorem sentence_supported (φ : CubicCheckerCore.Formula) : Supported (sentence φ) := by
  induction φ with
  | equal a b => exact .equal _ _
  | conj a b ha hb => exact .conj ha hb

theorem closed_check (a b : CubicCheckerCore.Term) :
    checkClosedConstructive (term a, term b) = CubicCheckerCore.checkClosed a b := by
  have compare (m n : Nat) : (m == n) = decide (m = n) := by
    cases h : (m == n) with
    | true => exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm
    | false => exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  exact (scCore_congr OptionLeafCore.checkEq (term_closedValue a) (term_closedValue b)).trans
    (compare (CubicCheckerCore.evalTerm a) (CubicCheckerCore.evalTerm b))

/-- Every proof tree translates, even if inference fails at a leaf. -/
theorem infer_compatibility (p : CubicCheckerCore.Proof) :
    infer (proof p) = (CubicCheckerCore.infer p).map sentence := by
  induction p with
  | refl a => rfl
  | closed a b =>
    change ((if checkClosedConstructive (term a, term b) then some (term a, term b) else none)
      >>= fun e => some (NFormula.equal e.1 e.2)) =
      (if CubicCheckerCore.checkClosed a b then
        some (CubicCheckerCore.Formula.equal a b) else none).map sentence
    rw [closed_check]
    cases CubicCheckerCore.checkClosed a b <;> rfl
  | conj p q hp hq =>
    change (infer (proof p) >>= fun a => infer (proof q) >>= fun b =>
        some (NFormula.conj a b)) =
      (CubicCheckerCore.infer p >>= fun a => CubicCheckerCore.infer q >>= fun b =>
        some (CubicCheckerCore.Formula.conj a b)).map sentence
    rw [hp,hq]
    cases CubicCheckerCore.infer p <;> cases CubicCheckerCore.infer q <;> rfl

/-- A conclusion different from the requested formula stays different. -/
theorem check_compatibility (p : CubicCheckerCore.Proof) (φ : CubicCheckerCore.Formula) :
    infer (proof p) = some (sentence φ) ↔ CubicCheckerCore.check p φ = true := by
  rw [infer_compatibility]
  constructor
  · intro h
    apply CubicCheckerCore.check_of_infer
    cases e : CubicCheckerCore.infer p with
    | none =>
      rw [e] at h
      cases h
    | some ψ =>
      rw [e] at h
      exact congrArg some (sentence_injective (Option.some.inj h))
  intro t
  have ok : CubicCheckerCore.infer p = some φ := of_decide_eq_true t
  exact congrArg (Option.map sentence) ok

theorem proof_weight (p : CubicCheckerCore.Proof) : scTrace_weight (proof p) = 0 := by
  induction p with
  | refl a => rfl
  | closed a b => rfl
  | conj p q hp hq =>
    exact scCore_congr Nat.max hp hq

theorem checked_zero {p : CubicCheckerCore.Proof} {φ : CubicCheckerCore.Formula}
    (ok : CubicCheckerCore.check p φ = true) :
    infer (proof p) = some (sentence φ) ∧ scTrace_weight (proof p) = 0 :=
  ⟨(check_compatibility p φ).mpr ok,proof_weight p⟩

/-- Generate an explicit tree directly from a core formula. The checker
    compares the two sides of each leaf and rejects any false equation. -/
def certificateFor : CubicCheckerCore.Formula → CubicCheckerCore.Proof
  | .equal a b => .closed a b
  | .conj a b => .conj (certificateFor a) (certificateFor b)

theorem certificateFor_iff (φ : CubicCheckerCore.Formula) :
    CubicCheckerCore.check (certificateFor φ) φ = true ↔ CubicCheckerCore.Holds φ := by
  constructor
  · exact CubicCheckerCore.check_sound _ _
  intro h
  apply CubicCheckerCore.check_of_infer
  induction φ with
  | equal a b =>
    exact CubicCheckerCore.infer_closed_of_checked a b
      (decide_eq_true (show CubicCheckerCore.evalTerm a = CubicCheckerCore.evalTerm b from h))
  | conj a b ha hb => exact CubicCheckerCore.infer_conj_of_infers (ha h.1) (hb h.2)

/-- The entire fragment has an exact decision at stage zero. This includes
    formulas with large literal numerals and arbitrarily many conjuncts. -/
theorem threshold_zero (ρ : Nat → Nat) (φ : CubicCheckerCore.Formula) :
    scThreshold ρ (sentence φ) 0 = true ↔ CubicCheckerCore.Holds φ := by
  apply (scThreshold_bounded ρ _ (sentence_supported φ) (sentence_closed φ) 0).trans
  constructor
  · rintro ⟨p,ok,_⟩
    exact (sentence_meaning ρ φ).mp (ConstructiveSoundness.trace_sound p _ ok ρ)
  intro h
  obtain ⟨ok,w⟩ := checked_zero ((certificateFor_iff φ).mpr h)
  exact ⟨_,ok,Nat.le_of_eq w⟩

theorem trace_iff (ρ : Nat → Nat) (φ : CubicCheckerCore.Formula) :
    (∃ p : TraceProof, infer p = some (sentence φ)) ↔ numberFormula ρ (sentence φ) := by
  constructor
  · rintro ⟨p,h⟩
    exact ConstructiveSoundness.trace_sound p _ h ρ
  intro t
  exact ⟨proof (certificateFor φ),
    (checked_zero ((certificateFor_iff φ).mpr ((sentence_meaning ρ φ).mp t))).1⟩

#print axioms term
#print axioms sentence
#print axioms proof
#print axioms term_value
#print axioms term_closed
#print axioms term_closedValue
#print axioms term_injective
#print axioms sentence_injective
#print axioms sentence_meaning
#print axioms sentence_closed
#print axioms sentence_supported
#print axioms closed_check
#print axioms infer_compatibility
#print axioms check_compatibility
#print axioms proof_weight
#print axioms checked_zero
#print axioms certificateFor
#print axioms certificateFor_iff
#print axioms threshold_zero
#print axioms trace_iff
end Concise.CubicCheckerBridge
