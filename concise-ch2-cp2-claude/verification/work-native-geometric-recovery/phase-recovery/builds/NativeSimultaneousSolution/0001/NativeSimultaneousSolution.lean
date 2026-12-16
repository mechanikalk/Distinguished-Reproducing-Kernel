import NativeReproduction
import NativeSignedMembershipJoint
import NativeCompletedQuadranceSymmetry

/-! One proof-bearing solution. The minimal family predicate below only
asks for the joint event on the generated, admitted domain. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeSimultaneousSolution
open NativeReproduction
open NativeJointSigned (Family Input Specified selected selected_specified direction
  specified_eq_selected dual specified_dual History Trace)
open NativeIntrinsicOperators (Raw Tests tests_iff recovered recovered_tests)
open NativeGeometricFixedPoint (Arithmetic JointSolution Reproduces arithmetic)
open NativeSignedMembership (SixIndex CarriesSix carries_six_iff)
open NativeCompletedQuadrance (readQuadrance readSpread)
open NativeAxisMeasurement (Triple Domain measure decode FitsLengths)
open NativeSelection (Vec Joint Identifies)
variable {I : Type}

def OperatorConclusions (f : Family I) (hf : Specified I f) (A : Raw I f.1) : Prop :=
  Tests A ∧ (∀ B, Tests B → B=A) ∧
  (∀ sign (s : Input sign I), Replays (fromOperators hf A (direction s))) ∧
  ∀ F, F≠A.base → A.times F (A.reciprocal F)=A.unit ∧
    A.times (A.reciprocal F) F=A.unit ∧ ∀ G, A.times F G=A.unit → G=A.reciprocal F

def AxisConclusions (f : Family I) (B : Arithmetic) : Prop :=
  JointSolution I (f,B) ∧ (∀ C, JointSolution I (f,C) → C=B) ∧ Reproduces (f,B) ∧
  ∀ (sign : Bool) (x p : Triple), Domain B sign x p →
    let qs := measure B sign x p
    (∀ t, FitsLengths B sign x p t ↔ t=qs) ∧
    NativeAxisConstruction.read qs.1=readQuadrance f.1 sign (decode x) (decode p) ∧
    NativeAxisConstruction.read qs.2=readSpread f.1 sign (decode x) (decode p) ∧
    B.plus qs.1 qs.2=B.one

structure Certificate (f : Family I) : Prop where
  equations : Events f
  nonzero : ∀ sign, f.1 sign ≠ fun _ _ => 0
  opposite : ∀ sign, dual (f.1 sign)=f.1 (!sign)
  dimension : ∀ m, (∃ u v : Vec m, Joint u v) ↔ m=2
  generator : ∀ m (u v : Vec m), Joint u v →
    ∃ e : m=2, ∃ d, Identifies (e ▸ u) (e ▸ v) d ∧
      ∀ c, Identifies (e ▸ u) (e ▸ v) c → c=d
  coverage : ∀ sign (u v : Vec 2), Joint u v → ∃ s : Input sign I,
    direction s=NativeSelection.point u ∧ NativeJointSigned.action s=NativeSelection.action u v
  joint : ∃ A B, OperatorConclusions f ((events_iff f).mp equations) A ∧ AxisConclusions f B ∧
    ∀ sign (s : Input sign I), fromOperators ((events_iff f).mp equations) A (direction s)=fromAxis B
  histories : ∀ sign (s : Input sign I), ∃ q : Trace I, History s q ∧
    (∀ r, History s r → r=q) ∧ ∀ n, q.2 n=f.1 sign ∧ q.1 (n+4)=q.1 n ∧
      q.1 (n+1)≠q.1 n ∧ q.1 (n+2)≠q.1 n ∧ q.1 (n+3)≠q.1 n

theorem certificate_iff (f : Family I) : Certificate f ↔ Events f := by
  refine ⟨Certificate.equations,fun h => ?_⟩
  have hf := (events_iff f).mp h
  refine ⟨h,fun sign => (hf sign).1,specified_dual f hf,
    NativeSelection.joint_iff_two,fun _ _ _ hj => NativeSelection.selected_identification (hj true),
    fun sign => NativeSelectedEvents.joint_input sign I,?_,?_⟩
  · obtain ⟨B,hB,hu⟩ := (NativeGeometricFixedPoint.extension_iff f).mp hf
    have ht := recovered_tests hf
    exact ⟨recovered hf,B,⟨ht,fun A => (tests_iff hf A).mp,
      fun _ s => replay hf _ ht s,NativeIntrinsicOperators.inverse_laws hf _ ht⟩,
      ⟨hB,hu,NativeGeometricFixedPoint.reproduces _ hB,NativeAxisMeasurement.measurement _ hB⟩,
      fun _ s => agreement hf _ ht B hB.2 s⟩
  · intro sign s
    obtain ⟨q,hq,hu⟩ := NativeJointSigned.exists_unique_history s
    refine ⟨q,hq,hu,fun n => ?_⟩
    rw [specified_eq_selected _ hf]
    exact (NativeJointSigned.history_at s q hq n).2.2

theorem unique_solution (I : Type) :
    ∃ f : Family I, Certificate f ∧ ∀ g, Events g → g=f :=
  ⟨selected I,(certificate_iff _).mpr ((events_iff _).mpr (selected_specified _)),
    fun g h => specified_eq_selected g ((events_iff g).mp h)⟩

/-- The additional cells carry the previous checked proofs throughout
every source history. They add no condition on a family at this index. -/
theorem simultaneous (f : Family (SixIndex I)) :
    (Certificate f ∧ CarriesSix f) ↔ Events f :=
  ⟨fun h => h.1.equations,fun h => ⟨(certificate_iff f).mpr h,
    (carries_six_iff _).mpr ((events_iff _).mp h)⟩⟩

theorem unique_carrying_solution (I : Type) :
    ∃ f : Family (SixIndex I), (Certificate f ∧ CarriesSix f) ∧ ∀ g, Events g → g=f := by
  obtain ⟨f,hf,hu⟩ := unique_solution (SixIndex I)
  exact ⟨f,(simultaneous f).mpr hf.equations,hu⟩

end Concise.NativeSimultaneousSolution
