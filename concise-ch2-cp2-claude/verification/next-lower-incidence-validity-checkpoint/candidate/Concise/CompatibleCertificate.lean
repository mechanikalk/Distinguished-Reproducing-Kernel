import Concise.CarriedCertificate
import Concise.LogicTransport

/-!
Bridge from finite expressions in the actual compatible carried frame
to accepted formulas of the unchanged native checker. Geometric meet and join
are literally CompatibleLogic.conjunction and CompatibleLogic.disjunction.
Each of the three frame-atom truth readouts has a structurally translated native
formula. Equality is certified by three explicit positive/negative equivalences;
proof trees contain only checked closed numeral leaves and existing propositional
introduction rules. No semantic truth or soundness field is certificate data.

The finite selections are encoded in the closed sentence itself. Its ProofMember
supplies the actual packet and its admitted frame. All geometric comparison,
compatibility, field/module foundations and the meaning of atom readouts remain
Lean semantic theorems. This is neither distributivity of arbitrary projective
subspaces nor a claim that the native checker proves every geometric proposition.
The noncompact context uses the full signed homogeneous carrier, not only CH2
interior point rays. Readout is inclusion of an entire frame atom, not arbitrary
vector membership in the span representing OR.
-/

namespace Concise.CompatibleCertificate

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership

abbrev Mask := Fin 3 → Bool

inductive Expr where
  | select (m : Mask)
  | meet (a b : Expr)
  | join (a b : Expr)

def bit : Expr → Fin 3 → Bool
  | .select m, i => m i
  | .meet a b, i => bit a i && bit b i
  | .join a b, i => bit a i || bit b i

def support (e : Expr) : Set (Fin 3) := {i | bit e i = true}

/-- Literal geometric operations; support is not their definition. -/
noncomputable def geometric {compact : Bool} {Index : Type*}
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) :
    Expr → Submodule ℂ CompatibleLogic.Carrier
  | .select m => LogicTransport.stateSubspace s hs {i | m i = true}
  | .meet a b => CompatibleLogic.conjunction (geometric s hs a) (geometric s hs b)
  | .join a b => CompatibleLogic.disjunction (geometric s hs a) (geometric s hs b)

variable {compact : Bool} {Index : Type*}
variable (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
variable (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)

theorem geometric_support (e : Expr) :
    geometric s hs e = LogicTransport.stateSubspace s hs (support e) := by
  induction e with
  | select m => rfl
  | meet a b ha hb =>
    rw [geometric, ha, hb]
    change CompatibleLogic.conjunction
      (CompatibleLogic.frameSubspace s.phase s.direction hs.2.1 hs.2.2 (support a))
      (CompatibleLogic.frameSubspace s.phase s.direction hs.2.1 hs.2.2 (support b)) = _
    rw [CompatibleLogic.conjunction, ← CompatibleLogic.frameSubspace_inter]
    congr 1
    ext i
    simp [support, bit, Bool.and_eq_true]
  | join a b ha hb =>
    rw [geometric, ha, hb]
    change CompatibleLogic.disjunction
      (CompatibleLogic.frameSubspace s.phase s.direction hs.2.1 hs.2.2 (support a))
      (CompatibleLogic.frameSubspace s.phase s.direction hs.2.1 hs.2.2 (support b)) = _
    rw [CompatibleLogic.disjunction_eq_sup, ← CompatibleLogic.frameSubspace_union]
    congr 1
    ext i
    simp [support, bit, Bool.or_eq_true]

theorem atom_readout (e : Expr) (i : Fin 3) :
    LogicTransport.stateAtom s hs i ≤ geometric s hs e ↔ bit e i = true := by
  rw [geometric_support]
  exact CompatibleLogic.frame_atom_le_iff s.phase s.direction hs.2.1 hs.2.2 (support e) i

theorem geometric_eq_iff_bits (a b : Expr) :
    geometric s hs a = geometric s hs b ↔ ∀ i, bit a i = bit b i := by
  rw [geometric_support, geometric_support]
  change CompatibleLogic.frameSubspace _ _ _ _ (support a) =
    CompatibleLogic.frameSubspace _ _ _ _ (support b) ↔ _
  rw [(CompatibleLogic.frameSubspace_injective s.phase s.direction hs.2.1 hs.2.2).eq_iff]
  constructor
  · intro h i
    have hh := Set.ext_iff.mp h i
    change (bit a i = true ↔ bit b i = true) at hh
    cases ha : bit a i <;> cases hb : bit b i <;> simp_all
  · intro h
    ext i
    simp only [support, Set.mem_setOf_eq, h i]

/-- Positive and negative atom truth in negation normal form. -/
def polarity : Expr → Fin 3 → Bool → NFormula
  | .select m, i, true => .equal (.lit (m i).toNat) (.lit 1)
  | .select m, i, false => .neg (.equal (.lit (m i).toNat) (.lit 1))
  | .meet a b, i, true => .conj (polarity a i true) (polarity b i true)
  | .meet a b, i, false => .disj (polarity a i false) (polarity b i false)
  | .join a b, i, true => .disj (polarity a i true) (polarity b i true)
  | .join a b, i, false => .conj (polarity a i false) (polarity b i false)

theorem polarity_meaning (e : Expr) (i : Fin 3) (b : Bool) (ρ : Nat → Nat) :
    numberFormula ρ (polarity e i b) ↔ bit e i = b := by
  induction e with
  | select m => cases b <;> cases hm : m i <;> simp [polarity, numberFormula, evalNumber, bit, hm]
  | meet a c ha hc =>
    cases b <;> simp only [polarity, numberFormula, ha, hc, bit]
    · cases bit a i <;> cases bit c i <;> decide
    · cases bit a i <;> cases bit c i <;> decide
  | join a c ha hc =>
    cases b <;> simp only [polarity, numberFormula, ha, hc, bit]
    · cases bit a i <;> cases bit c i <;> decide
    · cases bit a i <;> cases bit c i <;> decide

theorem positive_geometric_meaning (e : Expr) (i : Fin 3) (ρ : Nat → Nat) :
    numberFormula ρ (polarity e i true) ↔ LogicTransport.stateAtom s hs i ≤ geometric s hs e :=
  (polarity_meaning e i true ρ).trans (atom_readout s hs e i).symm

/-- Construct a proof of the calculated polarity; no truth proof is an input. -/
def witness : (e : Expr) → (i : Fin 3) → NProof
  | .select m, i => if m i then .eq (.closed (.lit 1, .lit 1)) else .neqClosed (.lit 0) (.lit 1)
  | .meet a b, i =>
    if bit a i then
      if bit b i then .conj (witness a i) (witness b i)
      else .disjRight (polarity a i false) (witness b i)
    else .disjLeft (witness a i) (polarity b i false)
  | .join a b, i =>
    if bit a i then .disjLeft (witness a i) (polarity b i true)
    else if bit b i then .disjRight (polarity a i true) (witness b i)
    else .conj (witness a i) (witness b i)

theorem witness_infers (e : Expr) (i : Fin 3) :
    inferNProof (witness e i) = some (polarity e i (bit e i)) := by
  induction e with
  | select m =>
    cases hm : m i <;>
      simp [witness, hm, bit, polarity, inferNProof, inferAProof, checkClosed,
        checkClosedNe, closedValue]
  | meet a b ha hb =>
    cases hA : bit a i <;> cases hB : bit b i <;>
      simp [witness, hA, hB, inferNProof, ha, hb, bit, polarity]
  | join a b ha hb =>
    cases hA : bit a i <;> cases hB : bit b i <;>
      simp [witness, hA, hB, inferNProof, ha, hb, bit, polarity]

def atomEquality (a b : Expr) (i : Fin 3) : NFormula :=
  .disj (.conj (polarity a i true) (polarity b i true))
    (.conj (polarity a i false) (polarity b i false))

def atomCertificate (a b : Expr) (i : Fin 3) : NProof :=
  if bit a i then
    .disjLeft (.conj (witness a i) (witness b i))
      (.conj (polarity a i false) (polarity b i false))
  else .disjRight (.conj (polarity a i true) (polarity b i true))
    (.conj (witness a i) (witness b i))

theorem atomCertificate_infers (a b : Expr) (i : Fin 3) (h : bit a i = bit b i) :
    inferNProof (atomCertificate a b i) = some (atomEquality a b i) := by
  cases hA : bit a i <;> have hB := h.symm.trans hA <;>
    simp [atomCertificate, hA, hB, inferNProof, witness_infers, atomEquality]

theorem atomEquality_meaning (a b : Expr) (i : Fin 3) (ρ : Nat → Nat) :
    numberFormula ρ (atomEquality a b i) ↔ bit a i = bit b i := by
  simp only [atomEquality, numberFormula, polarity_meaning]
  cases bit a i <;> cases bit b i <;> decide

-- Explicit finite indices avoid the library's NeZero numeral instance in
-- executable syntax. Each bound is checked by reduction; the values are identical.
def equalityFormula (a b : Expr) : NFormula :=
  .conj (atomEquality a b ⟨0, by decide⟩)
    (.conj (atomEquality a b ⟨1, by decide⟩) (atomEquality a b ⟨2, by decide⟩))

def certificate (a b : Expr) : TraceProof :=
  .base (.conj (atomCertificate a b ⟨0, by decide⟩)
    (.conj (atomCertificate a b ⟨1, by decide⟩) (atomCertificate a b ⟨2, by decide⟩)))

/-- The explicit indices retain exactly the previous formula syntax. -/
theorem equalityFormula_indices (a b : Expr) :
    equalityFormula a b =
      .conj (atomEquality a b 0) (.conj (atomEquality a b 1) (atomEquality a b 2)) := rfl

/-- The complete proof tree, not merely its interpreted meaning, is unchanged. -/
theorem certificate_indices (a b : Expr) :
    certificate a b =
      .base (.conj (atomCertificate a b 0) (.conj (atomCertificate a b 1) (atomCertificate a b 2))) := rfl

def code (a b : Expr) : Nat := ConstructiveEncoders.encodeTraceProof (certificate a b)

theorem code_eq_legacy (a b : Expr) : code a b = encodeTraceProof (certificate a b) :=
  ConstructiveEncoders.encodeTraceProof_eq _

theorem certificate_infers (a b : Expr) (h : ∀ i, bit a i = bit b i) :
    inferTraceProof (certificate a b) = some (equalityFormula a b) := by
  simp [certificate, inferTraceProof_base, inferNProof, atomCertificate_infers a b _ (h _), equalityFormula]

theorem equalityFormula_meaning (a b : Expr) (ρ : Nat → Nat) :
    numberFormula ρ (equalityFormula a b) ↔ geometric s hs a = geometric s hs b := by
  rw [geometric_eq_iff_bits]
  simp only [equalityFormula, numberFormula, atomEquality_meaning]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- Every actual subspace in this compatible context is represented. -/
theorem represents_compatible {P : Submodule ℂ CompatibleLogic.Carrier}
    (hP : LogicTransport.StateCompatible s hs P) : ∃ e, geometric s hs e = P := by
  classical
  obtain ⟨S, rfl⟩ := hP
  refine ⟨.select (fun i => decide (i ∈ S)), ?_⟩
  change LogicTransport.stateSubspace s hs {i | decide (i ∈ S) = true} =
    LogicTransport.stateSubspace s hs S
  congr 1
  ext i
  simp

/-- Every accepted code entails actual geometric equality; the code need not
be produced by our generator, and concrete acceptance is not used. -/
theorem geometric_of_accepted (a b : Expr) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula (equalityFormula a b)) = true) :
    geometric s hs a = geometric s hs b :=
  (equalityFormula_meaning s hs a b (fun _ => 0)).mp
    (ConstructiveCertifiedSoundness.legacy_checked_sound q _ hq (fun _ => 0))

/-- Exact completeness only for equality of finite expressions in this one
compatible frame, proved for this explicit generator and unchanged checker. -/
theorem generated_code_accepted_iff (a b : Expr) :
    checkTraceProofCode (code a b) (encodeNFormula (equalityFormula a b)) = true ↔
      geometric s hs a = geometric s hs b := by
  constructor
  · exact geometric_of_accepted s hs a b (code a b)
  · intro h
    apply (ConstructiveWitness.legacy_accepts_encoded _ _).2
    exact certificate_infers a b ((geometric_eq_iff_bits s hs a b).mp h)

def distributeLeft (a b c : Expr) : Expr := .meet a (.join b c)
def distributeRight (a b c : Expr) : Expr := .join (.meet a b) (.meet a c)

theorem distributivity_accepted (a b c : Expr) :
    checkTraceProofCode (code (distributeLeft a b c) (distributeRight a b c))
      (encodeNFormula (equalityFormula (distributeLeft a b c) (distributeRight a b c))) = true := by
  apply (ConstructiveWitness.legacy_accepts_encoded _ _).2
  apply certificate_infers
  intro i
  simp only [distributeLeft, distributeRight, bit]
  cases bit a i <;> cases bit b i <;> cases bit c i <;> rfl

def dualLeft (a b c : Expr) : Expr := .join a (.meet b c)
def dualRight (a b c : Expr) : Expr := .meet (.join a b) (.join a c)

theorem dual_distributivity_accepted (a b c : Expr) :
    checkTraceProofCode (code (dualLeft a b c) (dualRight a b c))
      (encodeNFormula (equalityFormula (dualLeft a b c) (dualRight a b c))) = true := by
  apply (ConstructiveWitness.legacy_accepts_encoded _ _).2
  apply certificate_infers
  intro i
  simp only [dualLeft, dualRight, bit]
  cases bit a i <;> cases bit b i <;> cases bit c i <;> rfl

/-- A mismatched frame selection is rejected by this same proof generator. -/
theorem corrupt_rejected :
    checkTraceProof (certificate (.select (fun _ => false)) (.select (fun _ => true)))
      (equalityFormula (.select (fun _ => false)) (.select (fun _ => true))) = false := by
  simp [checkTraceProof, certificate, inferTraceProof_base, inferNProof, atomCertificate,
    bit, witness, polarity, atomEquality, equalityFormula, inferAProof,
    checkClosed, closedValue, checkClosedNe]

variable {source : (datum compact).State} {ρ : Nat → Nat} {q : Nat}

/-- The proof packet itself supplies the actual admitted frame. -/
theorem geometric_of_member (a b : Expr) (h : ProofMember source ρ q (equalityFormula a b)) :
    geometric (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) a =
      geometric (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) b :=
  geometric_of_accepted _ _ a b q (SolutionMembership.proofMember_checked h)

theorem member_history (a b : Expr) (h : ProofMember source ρ q (equalityFormula a b)) (n : Nat) :
    CarriedCertificate.packetState (CarriedCertificate.member_at h n) =
        (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
      geometric (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
          (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n)) a =
        geometric (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
          (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n)) b :=
  ⟨CarriedCertificate.packet_at_eq_orbit h n, geometric_of_member a b (CarriedCertificate.member_at h n)⟩

theorem distributivity_solution_member (compact : Bool) (ρ : Nat → Nat) (a b c : Expr) :
    ∃ source : (datum compact).State,
      ProofMember source ρ (code (distributeLeft a b c) (distributeRight a b c))
        (equalityFormula (distributeLeft a b c) (distributeRight a b c)) := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff _ _ _ _).mpr ⟨hs, distributivity_accepted a b c⟩⟩

/-- Actual-event covariance moves the same expression's geometric subspace. -/
theorem geometric_event (e : Expr) :
    (geometric s hs e).map (LogicTransport.eventLinear s) =
      geometric (LogicTransport.next s) (LogicTransport.next_admitted hs) e := by
  rw [geometric_support, geometric_support]
  exact LogicTransport.event_context s hs (support e)

end Concise.CompatibleCertificate
