import NativeMovingCalculus
import NativeSevenAssignments

/-! The 30 claims, their checked derivations and point-valued gates in
one signed family. The fixed assignment and the signed family have
different types. Neither claim implies uniqueness of a presenting pair. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceCalculus
open NativeIncidenceClaims (seven exactly_seven fullBits)
open NativeGeometricClaims (Realized only_realized display Feedback feedback_iff)
open NativeIncidencePlane (ChartMap)
open NativeCompleteArchive (Registers prepare)
open NativeJointSigned (Family Input orbit)
open NativeSelfSelection (Equations)
open NativeMovingCalculus (AtStep)
open NativeSignedMembership (sourceView)
universe u
variable {X : Type} {Q : X → X → Prop} {I : Type}

/-- A finite list describes all fixed assignments, even though each
assignment has an unbounded address space. -/
theorem classification :
    seven.length=7 ∧ seven.Nodup ∧
    ∀ b, (b ∈ seven ∧ Realized b) ↔ b=fullBits := by
  refine ⟨exactly_seven.1,exactly_seven.2.1,fun b => ?_⟩
  rw [← exactly_seven.2.2 b]
  exact only_realized b

theorem point_classification (C : ChartMap Q) :
    let xs := seven.map (display C)
    xs.length=7 ∧ xs.Nodup ∧ ∀ q, Feedback Q C.E C.F q ↔ q ∈ xs := by
  intro xs
  have inj (b c : Nat → Bool) (h : display C b=display C c) : b=c :=
    funext fun i => (C.bitPoint_eq _ _).mp (congrFun h i)
  refine ⟨by simp only [xs,List.length_map,exactly_seven.1],?_,?_⟩
  · exact List.Pairwise.map (display C) (fun b c (h : b≠c) he => h (inj _ _ he)) exactly_seven.2.1
  · intro q
    constructor
    · intro h
      have hb (i : Nat) := (C.bit (q i)).mp (h i).1
      let b : Nat → Bool := fun i => Classical.choose (hb i)
      have he : q=display C b := funext fun i => Classical.choose_spec (hb i)
      rw [he] at h
      exact List.mem_map.mpr ⟨b,(exactly_seven.2.2 b).mp ((feedback_iff _ _).mp h),he.symm⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact (feedback_iff _ _).mpr ((exactly_seven.2.2 b).mpr hb)

/-- Preserving the checked contents of every prepared history follows
from the equations for the whole signed family. -/
def Solution (f : Family (Registers I)) : Prop :=
  Equations f ∧ NativeFamilySelection.Solution.{u} f ∧
  ∀ sign (s : Input sign I) (t : Nat),
    let a := orbit (prepare s) t
    AtStep.{u} f a ∧ sourceView (sourceView (sourceView (sourceView a)))=orbit s t ∧
    ∀ i, NativeJointSigned.content a (.inl (.inl (.inl (.inl i))))=
      NativeJointSigned.content (orbit s t) i

theorem solution_iff (f : Family (Registers I)) : Solution.{u} f ↔ Equations f := by
  refine ⟨And.left,fun h => ⟨h,?_,fun _ s t => NativeMovingCalculus.history.{u} f h s t⟩⟩
  have hr := (NativeSelfSelection.equations_iff _).mp h
  have hi := (NativeRelationSelection.equations_iff _).mp hr
  have hl := (NativeIncidence.equations_iff _).mp hi
  exact ((NativeReturnObservations.simultaneous.{u} f).mp hl).1

theorem unique_solution (I : Type) :
    ∃ f : Family (Registers I), Solution.{u} f ∧ ∀ g, Equations g → g=f := by
  obtain ⟨f,hf,hu⟩ := NativeSelfSelection.unique (Registers I)
  exact ⟨f,(solution_iff _).mpr hf,hu⟩

theorem witness (I : Type) (sign : Bool) :
    ∃ (f : Family (Registers I)) (a : Input sign (Registers I)),
      Solution.{u} f ∧ ∀ t, AtStep.{u} f (orbit a t) := by
  obtain ⟨f,hf,_⟩ := unique_solution.{u} I
  let s := NativeJointSigned.seed sign I
  exact ⟨f,prepare s,hf,fun t => (hf.2.2 sign s t).1⟩

end Concise.NativeIncidenceCalculus
