import Concise
import Lean

/-! Proof-only replacements. The elaborator retrieves the exact historical type,
    without taking any part of the proof. The separate kernel run keeps every
    definition and constructor unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option backward.match.sparseCases false
set_option linter.all false

namespace Concise.TypeRepair
open Lean Elab Term Meta in
elab "formerType% " n:ident : term => do
  return (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type

universe u_1

theorem successor : formerType% Nat.succ_ne_zero :=
  fun _ h => Nat.noConfusion h

theorem division : formerType% Nat.div_lt_self := by
  intro n k hn hk
  cases h : n / k with
  | zero => exact hn
  | succ q =>
    have pos : 0 < k := Nat.lt_trans (Nat.succ_pos 0) hk
    have step := ConstructiveRoundtrip.division_decomposition n k pos
    rw [h] at step
    have inc := Nat.mul_lt_mul_of_pos_right hk (Nat.succ_pos q)
    rw [Nat.one_mul] at inc
    have s := Nat.lt_of_lt_of_le inc (Nat.le_add_right _ (n % k))
    rw [step] at s
    exact s

theorem negZero : formerType% SubtractionMonoid.toSubNegZeroMonoid._proof_1 :=
  fun {α} [_] => SubtractionMonoid.neg_eq_of_add 0 0 (AddZeroClass.zero_add _)

open Drk.Logicality.NativeArithmetic
open ConstructiveTreeChecker

theorem leaf : formerType% Concise.ConstructiveTreeChecker.checkClosed_eq := by
  intro e
  unfold checkClosedConstructive checkClosed
  cases closedValue e.1 <;> cases closedValue e.2 <;> rfl

theorem negLeaf : formerType% Concise.ConstructiveTreeChecker.checkClosedNe_eq := by
  intro a b
  unfold checkClosedNeConstructive checkClosedNe
  cases closedValue a <;> cases closedValue b <;> rfl

theorem arithmetic : formerType% Concise.ConstructiveTreeChecker.inferAProof_eq := by
  intro p
  induction p with
  | refl a | addComm a b => rfl
  | closed e =>
    exact congrArg (fun b : Bool => if b then some e else none) (leaf e)
  | symm p ih =>
    exact congrArg (fun x : Option Equation => do let e ← x; return (e.2,e.1)) ih
  | trans p q h k =>
    exact congrArg₂ (fun x y : Option Equation => do
      let e ← x
      let f ← y
      if e.2 = f.1 then some (e.1,f.2) else none) h k
  | plus p q h k =>
    exact congrArg₂ (fun x y : Option Equation => do
      let e ← x
      let f ← y
      return (ATerm.plus e.1 f.1,ATerm.plus e.2 f.2)) h k
  | times p q h k =>
    exact congrArg₂ (fun x y : Option Equation => do
      let e ← x
      let f ← y
      return (ATerm.times e.1 f.1,ATerm.times e.2 f.2)) h k
  | inst i a p h =>
    exact congrArg (fun x : Option Equation => do let e ← x; return substituteEquation i a e) h

theorem number : formerType% Concise.ConstructiveTreeChecker.inferNProof_eq := by
  intro p
  induction p with
  | eq p =>
    exact congrArg (fun x : Option Equation => do let e ← x; return NFormula.equal e.1 e.2)
      (arithmetic p)
  | neqClosed a b =>
    exact congrArg (fun x : Bool => if x then some (NFormula.neg (.equal a b)) else none)
      (negLeaf a b)
  | conj p q h k =>
    exact congrArg₂ (fun x y : Option NFormula => do return NFormula.conj (← x) (← y)) h k
  | disjLeft p ψ h =>
    exact congrArg (fun x : Option NFormula => do return NFormula.disj (← x) ψ) h
  | disjRight φ p h =>
    exact congrArg (fun x : Option NFormula => do return NFormula.disj φ (← x)) h
  | existsIntro i n body p h =>
    exact congrArg (fun x : Option NFormula => do
      let φ ← x
      if φ = substituteNFormula i n body then some (NFormula.existsReg i body) else none) h
  | allIntro i p h =>
    exact congrArg (fun x : Option NFormula => do return NFormula.neg (.existsReg i (.neg (← x)))) h

theorem accepted : formerType% Concise.ConstructiveTreeChecker.accepted_exactly := by
  intro p φ
  unfold checkNProofTreeConstructive
  rw [number]
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

open CompactCubicCore

theorem allTrue {α : Type} (f : α → Bool) (xs : List α) (h : xs.all f = true)
    (x : α) (m : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases m
  | cons a l ih =>
    have p := ConstructiveSoundness.and_true (f a) (l.all f) h
    cases m with
    | head => exact p.1
    | tail _ g => exact ih p.2 g

theorem coefficients : formerType% Concise.CubicCertificate.coefficientCalculations_checked :=
  allTrue (fun e => checkClosed (CubicCertificate.coefficientEquation e)) candidates (by decide)

open CubicCheckerBridge
theorem translated (a : CubicCheckerCore.Term) :
    closedValue (term a) = some (CubicCheckerCore.evalTerm a) := by
  induction a with
  | lit n => rfl
  | plus a b ha hb =>
    change (closedValue (term a) >>= fun i =>
      closedValue (term b) >>= fun j => some (i + j)) = _
    rw [ha,hb]
    rfl

theorem bridge : formerType% Concise.CubicCheckerBridge.closed_check := by
  intro a b
  unfold checkClosed
  change Drk.Logicality.NativeArithmetic.checkClosed.match_1 _ (closedValue (term a))
      (closedValue (term b)) _ _ = _
  rw [translated,translated]
  rfl

theorem ten (P : Fin 10 → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4)
    (p5 : P 5) (p6 : P 6) (p7 : P 7) (p8 : P 8) (p9 : P 9) : ∀ i, P i := by
  refine fun i => Fin.cases p0 ?_ i
  refine fun i => Fin.cases p1 ?_ i
  refine fun i => Fin.cases p2 ?_ i
  refine fun i => Fin.cases p3 ?_ i
  refine fun i => Fin.cases p4 ?_ i
  refine fun i => Fin.cases p5 ?_ i
  refine fun i => Fin.cases p6 ?_ i
  refine fun i => Fin.cases p7 ?_ i
  refine fun i => Fin.cases p8 ?_ i
  refine fun i => Fin.cases p9 ?_ i
  exact fun i => Fin.elim0 i

theorem first : formerType% Concise.CubicBridge.first_degree := by
  apply ten <;> rfl

theorem second : formerType% Concise.CubicBridge.second_degree := by
  apply ten <;> rfl

open CompatibleCertificate

theorem conjStep {p q : NProof} {a b : NFormula} (h : inferNProof p = some a)
    (k : inferNProof q = some b) : inferNProof (.conj p q) = some (.conj a b) :=
  congrArg₂ (fun x y : Option NFormula => do return NFormula.conj (← x) (← y)) h k

theorem leftStep {p : NProof} {a : NFormula} (b : NFormula) (h : inferNProof p = some a) :
    inferNProof (.disjLeft p b) = some (.disj a b) :=
  congrArg (fun x : Option NFormula => do return NFormula.disj (← x) b) h

theorem rightStep {p : NProof} (a : NFormula) {b : NFormula} (h : inferNProof p = some b) :
    inferNProof (.disjRight a p) = some (.disj a b) :=
  congrArg (fun x : Option NFormula => do return NFormula.disj a (← x)) h

theorem certificate : formerType% Concise.CompatibleCertificate.witness_infers := by
  intro e i
  induction e with
  | select m =>
    unfold bit witness
    cases h : m i <;> unfold polarity <;> rw [h] <;> rfl
  | meet a b ha hb =>
    unfold bit witness
    cases h : bit a i <;> cases k : bit b i <;> rw [h] at ha <;> rw [k] at hb
    · exact leftStep (polarity b i false) ha
    · exact leftStep (polarity b i false) ha
    · exact rightStep (polarity a i false) hb
    · exact conjStep ha hb
  | join a b ha hb =>
    unfold bit witness
    cases h : bit a i <;> cases k : bit b i <;> rw [h] at ha <;> rw [k] at hb
    · exact conjStep ha hb
    · exact rightStep (polarity a i true) hb
    · exact leftStep (polarity b i true) ha
    · exact leftStep (polarity b i true) ha

theorem atom : formerType% Concise.CompatibleCertificate.atomCertificate_infers := by
  intro a b i e
  have ha := certificate a i
  have hb := certificate b i
  unfold atomCertificate atomEquality
  rw [← e] at hb
  cases h : bit a i <;> rw [h] at ha hb
  · exact rightStep (.conj (polarity a i true) (polarity b i true)) (conjStep ha hb)
  · exact leftStep (.conj (polarity a i false) (polarity b i false)) (conjStep ha hb)

theorem traceLeft (a b : Nat) : a < 1 + a + b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem traceRight (a b : Nat) : b < 1 + a + b :=
  Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _))

theorem traceEnd (a b c d : Nat) : d < 1 + a + b + c + d :=
  Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

theorem traceList (ps : List TraceProof) : sizeOf ps = TraceProof._sizeOf_2 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (Nat.add (1+sizeOf p)) ih

theorem traceBound (a b c d : Nat) (ps : List TraceProof) :
    sizeOf ps < 1 + a + b + c + d + TraceProof._sizeOf_2 ps := by
  rw [traceList]
  exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))

theorem encode1 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_1 :=
  fun p q => traceLeft (sizeOf p) (sizeOf q)

theorem encode2 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_2 :=
  fun p q => traceRight (sizeOf p) (sizeOf q)

theorem encode3 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_3 :=
  fun p ψ => traceLeft (sizeOf p) (sizeOf ψ)

theorem encode4 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_4 :=
  fun φ q => traceRight (sizeOf φ) (sizeOf q)

theorem encode5 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_5 :=
  fun i n body p => traceEnd (sizeOf i) (sizeOf n) (sizeOf body) (sizeOf p)

theorem encode6 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_6 :=
  fun i k b r ps => traceBound (sizeOf i) (sizeOf k) (sizeOf b) (sizeOf r) ps

theorem encode7 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_7 :=
  fun p ps => traceLeft (sizeOf p) (sizeOf ps)

theorem encode8 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_8 :=
  fun p ps => traceRight (sizeOf p) (sizeOf ps)

theorem infer1 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1 :=
  fun p q => traceLeft (sizeOf p) (sizeOf q)

theorem infer2 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_2 :=
  fun p q => traceRight (sizeOf p) (sizeOf q)

theorem infer3 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_3 :=
  fun p ψ => traceLeft (sizeOf p) (sizeOf ψ)

theorem infer4 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_4 :=
  fun φ q => traceRight (sizeOf φ) (sizeOf q)

theorem infer5 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_5 :=
  fun i n body p => traceEnd (sizeOf i) (sizeOf n) (sizeOf body) (sizeOf p)

theorem infer6 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_6 :=
  fun i k b r ps => traceBound (sizeOf i) (sizeOf k) (sizeOf b) (sizeOf r) ps

theorem infer7 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_7 :=
  fun _ _ _ p ps => traceLeft (sizeOf p) (sizeOf ps)

theorem infer8 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_8 :=
  fun _ _ _ p ps => traceRight (sizeOf p) (sizeOf ps)

/- The following declarations expose historical types as propositions.
   They are separate from the proofs and do not assert the propositions. -/
def inspect1 : Prop := formerType% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2
def inspect2 : Prop := formerType% Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8
def inspect3 : Prop := formerType% Concise.ProjectiveArithmetic.add_valid._simp_1_32
def inspect4 : Prop := formerType% Concise.ProjectiveArithmetic.frame_domains._simp_1_5
def inspect5 : Prop := formerType% Concise.ProjectiveArithmetic.mul_valid._simp_1_33
def inspect6 : Prop := formerType% Concise.ProjectiveArithmetic.neg_valid._simp_1_31
def inspect7 : Prop := formerType% Concise.ProjectiveArithmetic.sub_valid._simp_1_33
def inspect8 : Prop := formerType% Concise.ProjectiveReciprocal.division_valid._simp_1_7
def inspect9 : Prop := formerType% Concise.ProjectiveReciprocal.reciprocal_valid._simp_1_7
def inspect10 : Prop := formerType% Concise.CompatibleCertificate.certificate_infers
def inspect11 : Prop := formerType% Concise.CompatibleCertificate.code_eq_legacy
def inspect12 : Prop := formerType% Concise.CompatibleCertificate.corrupt_rejected
def inspect13 : Prop := formerType% Concise.ConstructiveEncoders.encodeTraceChildren_eq
def inspect14 : Prop := formerType% Concise.ConstructiveEncoders.encodeTraceProof_eq
def inspect15 : Prop := formerType% Concise.ConstructiveTraceChecker.accepted_exactly
def inspect16 : Prop := formerType% Concise.ConstructiveTraceChecker.check_eq
def inspect17 : Prop := formerType% Concise.ConstructiveTraceChecker.children_eq
def inspect18 : Prop := formerType% Concise.ConstructiveTraceChecker.infer_eq
def inspect19 : Prop := formerType% Concise.ConstructiveWitness.accepted_encoded
def inspect20 : Prop := formerType% Concise.CubicCertificate.certificateCode_eq_legacy
def inspect21 : Prop := formerType% Concise.CubicCertificate.certificate_accepted
def inspect22 : Prop := formerType% Concise.CubicCertificate.certificate_infers
def inspect23 : Prop := formerType% Concise.CubicCertificate.coefficientCertificates_infer
def inspect24 : Prop := formerType% Concise.CubicCheckerBridge.certificate_accepted_from_core
def inspect25 : Prop := formerType% Concise.CubicCheckerBridge.check_compatibility
def inspect26 : Prop := formerType% Concise.CubicCheckerBridge.infer_compatibility
def inspect27 : Prop := formerType% Concise.ProductSolution.code_eq_legacy

end Concise.TypeRepair
