/- Append to the pinned Repair source. All new replacements have the
   original type with its exact universe parameters. -/
set_option maxHeartbeats 24000000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option genInjectivity false
set_option linter.all false
namespace Concise.TraceRepair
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


def encoder (x : TraceProof ⊕' List TraceProof) :
    PSum.casesOn x (fun _ => Nat) (fun _ => Nat) :=
  PSum.casesOn (motive := fun x => PSum.casesOn x (fun _ => Nat) (fun _ => Nat))
    x ConstructiveEncoders.encodeTraceProof ConstructiveEncoders.encodeTraceChildren

theorem encoder_agrees (x : TraceProof ⊕' List TraceProof) :
    encodeTraceProof._mutual x = encoder x := by
  delta encodeTraceProof._mutual
  apply fuel
  intro z recf ih
  cases z with
  | inl p =>
    cases p with
    | base q | closedNotLess k a b => rfl
    | conj p q =>
      exact congrArg₂ (fun a b : Nat => 7 * Nat.pair a b + 2)
        (ih (.inl p) (TypeRepair.encode1 p q)) (ih (.inl q) (TypeRepair.encode2 p q))
    | disjLeft p ψ =>
      exact congrArg (fun a : Nat => 7 * Nat.pair a (encodeNFormula ψ) + 3)
        (ih (.inl p) (TypeRepair.encode3 p ψ))
    | disjRight φ q =>
      exact congrArg (fun a : Nat => 7 * Nat.pair (encodeNFormula φ) a + 4)
        (ih (.inl q) (TypeRepair.encode4 φ q))
    | existsIntro i n body p =>
      exact congrArg (fun a : Nat =>
        7 * Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) a)) + 5)
        (ih (.inl p) (TypeRepair.encode5 i n body p))
    | bounded i k b r ps =>
      exact congrArg (fun a : Nat =>
        7 * Nat.pair i (Nat.pair k (Nat.pair (encodeATerm b)
          (Nat.pair (encodeNFormula r) a))) + 6)
        (ih (.inr ps) (TypeRepair.encode6 i k b r ps))
  | inr ps =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      exact congrArg₂ (fun a b : Nat => Nat.pair a b + 1)
        (ih (.inl p) (TypeRepair.encode7 p ps)) (ih (.inr ps) (TypeRepair.encode8 p ps))

theorem proof13 : formerType% Concise.ConstructiveEncoders.encodeTraceChildren_eq :=
  fun ps => by delta encodeTraceChildren; exact (encoder_agrees (.inr ps)).symm

theorem proof14 : formerType% Concise.ConstructiveEncoders.encodeTraceProof_eq :=
  fun p => by delta encodeTraceProof; exact (encoder_agrees (.inl p)).symm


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

theorem proof17 : formerType% Concise.ConstructiveTraceChecker.children_eq :=
  fun i row start ps => by delta checkTraceChildren; exact (tree_agrees (.inr ⟨i,row,start,ps⟩)).symm

theorem proof18 : formerType% Concise.ConstructiveTraceChecker.infer_eq :=
  fun p => by delta inferTraceProof; exact (tree_agrees (.inl p)).symm

theorem proof16 : formerType% Concise.ConstructiveTraceChecker.check_eq :=
  fun p φ => congrArg (fun a : Option NFormula => decide (a = some φ)) (proof18 p)

theorem proof15 : formerType% Concise.ConstructiveTraceChecker.accepted_exactly := by
  intro p φ
  rw [proof16]
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

theorem proof19 : formerType% Concise.ConstructiveWitness.accepted_encoded := by
  intro p φ
  rw [← proof18]
  exact ConstructiveWitness.accepted_encoded_structural p φ


theorem base (p : NProof) : inferTraceProof (.base p) = inferNProof p :=
  (proof18 _).symm.trans (TypeRepair.number p)

theorem join (p q : TraceProof) :
    inferTraceProof (.conj p q) =
      (do return NFormula.conj (← inferTraceProof p) (← inferTraceProof q)) := by
  rw [← proof18,ConstructiveTraceChecker.infer_conj,proof18,proof18]

theorem accepted (p : TraceProof) (φ : NFormula) :
    checkTraceProof p φ = true ↔ inferTraceProof p = some φ :=
  ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

theorem proof10 : formerType% Concise.CompatibleCertificate.certificate_infers := by
  intro a b h
  apply (base _).trans
  let i : Fin 3 := ⟨0,by decide⟩
  let j : Fin 3 := ⟨1,by decide⟩
  let k : Fin 3 := ⟨2,by decide⟩
  exact TypeRepair.conjStep (TypeRepair.atom a b i (h i))
    (TypeRepair.conjStep (TypeRepair.atom a b j (h j)) (TypeRepair.atom a b k (h k)))

theorem proof11 : formerType% Concise.CompatibleCertificate.code_eq_legacy :=
  fun a b => proof14 _

theorem proof12 : formerType% Concise.CompatibleCertificate.corrupt_rejected := by
  rw [← proof16]
  rfl

theorem proof20 : formerType% Concise.CubicCertificate.certificateCode_eq_legacy := proof14 _

open CubicCertificate in
theorem proof23 : formerType% Concise.CubicCertificate.coefficientCertificates_infer := by
  intro es h
  induction es with
  | nil => exact base _
  | cons e es ih =>
    have head : inferAProof (.closed (coefficientEquation e)) =
        some (coefficientEquation e) := if_pos (h e (.head _))
    have left : inferTraceProof (.base (.eq (.closed (coefficientEquation e)))) =
        some (.equal (coefficientEquation e).1 (coefficientEquation e).2) :=
      (base _).trans (congrArg (fun x : Option Equation => do
        let a ← x
        return NFormula.equal a.1 a.2) head)
    have right := ih (fun x mem => h x (.tail _ mem))
    apply (join _ _).trans
    exact congrArg₂ (fun a b : Option NFormula => do return NFormula.conj (← a) (← b))
      left right

theorem proof22 : formerType% Concise.CubicCertificate.certificate_infers :=
  proof23 CompactCubicCore.candidates TypeRepair.coefficients

theorem proof21 : formerType% Concise.CubicCertificate.certificate_accepted :=
  (accepted _ _).mpr proof22

theorem proof27 : formerType% Concise.ProductSolution.code_eq_legacy :=
  fun p => proof14 _


open CubicCheckerBridge

theorem proof26 : formerType% Concise.CubicCheckerBridge.infer_compatibility := by
  intro p
  induction p with
  | refl a =>
    exact base (.eq (.refl (term a)))
  | closed a b =>
    let e : Equation := (term a,term b)
    have alg : inferAProof (.closed e) =
        (if CubicCheckerCore.checkClosed a b then some e else none) :=
      congrArg (fun ok : Bool => if ok then some e else none) (TypeRepair.bridge a b)
    apply (base (.eq (.closed e))).trans
    change (do let pair ← inferAProof (.closed e)
               return NFormula.equal pair.1 pair.2) = _
    rw [alg]
    change _ = Option.map sentence
      (if CubicCheckerCore.checkClosed a b then some (CubicCheckerCore.Formula.equal a b) else none)
    cases CubicCheckerCore.checkClosed a b <;> rfl
  | conj p q hp hq =>
    apply (join (proof p) (proof q)).trans
    rw [hp,hq]
    change _ = Option.map sentence (do
      return CubicCheckerCore.Formula.conj (← CubicCheckerCore.infer p) (← CubicCheckerCore.infer q))
    cases CubicCheckerCore.infer p <;> cases CubicCheckerCore.infer q <;> rfl

theorem proof25 : formerType% Concise.CubicCheckerBridge.check_compatibility := by
  intro p φ
  apply Iff.trans (accepted _ _)
  rw [proof26]
  unfold CubicCheckerCore.check
  constructor
  · intro eq
    apply decide_eq_true
    cases e : CubicCheckerCore.infer p with
    | none => rw [e] at eq; cases eq
    | some ψ =>
      rw [e] at eq
      exact congrArg some (sentence_injective (Option.some.inj eq))
  intro ok
  rw [of_decide_eq_true ok]
  rfl

theorem proof24 : formerType% Concise.CubicCheckerBridge.certificate_accepted_from_core :=
  (proof25 CubicCheckerCore.certificate CubicCheckerCore.formula).mpr
    CubicCheckerCore.certificate_accepted

end Concise.TraceRepair
