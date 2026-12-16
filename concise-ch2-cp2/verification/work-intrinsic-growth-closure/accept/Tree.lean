set_option maxHeartbeats 24000000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option genInjectivity false
set_option linter.all false
namespace Concise.AcceptSupport
open Drk.Logicality.NativeArithmetic
universe u v

/-- Compare with a recursive specification pointwise at each smaller
    call. Induction on fuel avoids equality between functions. -/
theorem fuel {α : Sort u} {C : α → Sort v} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → C y) → C x)
    (G : ∀ x, C x)
    (step : ∀ x (recf : (y : α) → InvImage (· < ·) h y x → C y),
      (∀ y hy, recf y hy = G y) → F x recf = G x)
    (x : α) : WellFounded.Nat.fix h F x = G x := by
  suffices all : ∀ n x (lt : h x < n), WellFounded.Nat.fix.go h F n x lt = G x by
    unfold WellFounded.Nat.fix
    exact all _ _ _
  intro n
  induction n with
  | zero => exact fun x lt => (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro x lt
    exact step x (fun y hy => WellFounded.Nat.fix.go h F n y
      (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ lt))) (fun y hy => ih y _)


def tree (x : TraceProof ⊕' ((_ : Nat) ×' (_ : NFormula) ×' (_ : Nat) ×' List TraceProof)) :
    PSum.casesOn x (fun _ => Option NFormula) (fun _ => Bool) :=
  PSum.casesOn (motive := fun x => PSum.casesOn x (fun _ => Option NFormula) (fun _ => Bool))
    x ConstructiveTraceChecker.infer (fun v =>
      ConstructiveTraceChecker.checkChildren v.1 v.2.1 v.2.2.1 v.2.2.2)

theorem tree_agrees
    (x : TraceProof ⊕' ((_ : Nat) ×' (_ : NFormula) ×' (_ : Nat) ×' List TraceProof)) :
    inferTraceProof._mutual x = tree x := by
  delta inferTraceProof._mutual
  apply fuel
  intro z recf ih
  cases z with
  | inl p =>
    cases p with
    | base q => exact (TypeRepair.number q).symm
    | closedNotLess k a b => rfl
    | conj p q =>
      exact congrArg₂ (fun a b : Option NFormula => do return NFormula.conj (← a) (← b))
        (ih (.inl p) (TypeRepair.infer1 p q)) (ih (.inl q) (TypeRepair.infer2 p q))
    | disjLeft p ψ =>
      exact congrArg (fun a : Option NFormula => do return NFormula.disj (← a) ψ)
        (ih (.inl p) (TypeRepair.infer3 p ψ))
    | disjRight φ q =>
      exact congrArg (fun a : Option NFormula => do return NFormula.disj φ (← a))
        (ih (.inl q) (TypeRepair.infer4 φ q))
    | existsIntro i n body p =>
      exact congrArg (fun a : Option NFormula => do
        let φ ← a
        if φ = substituteNFormula i n body then some (NFormula.existsReg i body) else none)
        (ih (.inl p) (TypeRepair.infer5 i n body p))
    | bounded i k b r ps =>
      exact congrArg (fun a : Bool => do
        let B ← closedValue b
        if k ≠ i ∧ ps.length = B + 1 ∧ a = true
        then some (boundedAt i k b r) else none)
        (ih (.inr ⟨i,r,0,ps⟩) (TypeRepair.infer6 i k b r ps))
  | inr arg =>
    obtain ⟨i,row,start,ps⟩ := arg
    cases ps with
    | nil => rfl
    | cons p ps =>
      exact congrArg₂ (fun (a : Option NFormula) (b : Bool) =>
        decide (a = some (substituteNFormula i start row)) && b)
        (ih (.inl p) (TypeRepair.infer7 i row start p ps))
        (ih (.inr ⟨i,row,start+1,ps⟩) (TypeRepair.infer8 i row start p ps))

theorem inferAgreement : ∀ p, ConstructiveTraceChecker.infer p = inferTraceProof p :=
  fun p => by delta inferTraceProof; exact (tree_agrees (.inl p)).symm

theorem checkAgreement : ∀ p φ, ConstructiveTraceChecker.check p φ = checkTraceProof p φ :=
  fun p φ => congrArg (fun a : Option NFormula => decide (a = some φ)) (inferAgreement p)

end Concise.AcceptSupport

