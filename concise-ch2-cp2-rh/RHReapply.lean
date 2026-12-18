import RHObservedPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {R : X → X → Prop} {K L U V : X → X → X → Prop}
variable {Z T W : Prop} {B : OnFrame}

/-- Apply the roster on the original carrier. The frame and orientation
    are fixed before any history is chosen. Each endpoint retains enough
    information to restart the same test there. -/
def Reapplied (Z : Prop) (B : OnFrame) : Prop :=
  ∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    hs_member K L (Z ∧ ObservedPair Q e K L) →
    ∃ (o f : X) (M D P : X → X → Prop) (i : X) (H : X → X → Prop)
      (Y : Type) (R : Y → Y → Prop) (a b c : Y) (F : Y → X) (sp : Spine R a b c),
      Presented K e R a b c F ∧ rw_marked Q e o f M D P ∧ RootMotion Q e H ∧
      H e i ∧ Turn Q e o i ∧ (∃ A, FullReply K A) ∧
      ∀ W U V T, hs_course K L W U V T →
        (hs_member U V T ↔ W) ∧ hs_member U V (Z ∧ ObservedPair Q e U V) ∧
        hs_member U V (Concise.ContactInput.datum Q ∧ hs_shared Q e U V ∧
          B X Q e o f M D P i H K L Y R a b c F sp ∧
          B X Q e o f M D P i H U V Y R a b c F sp)

/-- Derive the applications from the read statement. This construction
    cannot select a different model to perform the replay. -/
theorem reapply (Z : Prop) (B : OnFrame) (derive : Z → AtSolution B) :
    Reapplied Z B := by
  intro X Q e K L saved
  obtain ⟨z,live⟩ := observed_read saved
  obtain ⟨o,f,M,D,P,i,H,Y,R,a,b,c,F,sp,chart,_,w,root,ei,hi,next,all⟩ :=
    registers_of_ongoing live
  refine ⟨o,f,M,D,P,i,H,Y,R,a,b,c,F,sp,chart,w,root,ei,hi,next,?_⟩
  intro W U V T path
  obtain ⟨here,read,h⟩ := all Z B z (derive z) W U V T path
  obtain ⟨_,initial,applied,datum,shared,_,_,_,_,_,_,_,_,write⟩ := hs_member_read h
  exact ⟨read,observed_write here z,(write _).mp ⟨datum,shared,initial,applied⟩⟩

/-- Enlarge a statement with its application, the derivation that
    produces that application and the local reading and replay laws. -/
def FoldStep (Z : Prop) (B : OnFrame) : Prop :=
  Z ∧ AtSolution B ∧ (Z → AtSolution B) ∧ Reapplied Z B ∧
  ((Z → AtSolution B) → Reapplied Z B) ∧
  ∀ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    hs_member K L (Z ∧ ObservedPair Q e K L) ↔ Z ∧ hs_ongoing Q e K L

/-- Any finite number of such enlargements, including zero. -/
def FoldDepth (Z : Prop) (B : OnFrame) (T : Prop) : Prop :=
  ∀ C : Prop → Prop, C Z → (∀ A, C A → C (FoldStep A B)) → C T

theorem fold_start (Z : Prop) (B : OnFrame) : FoldDepth Z B Z :=
  fun _ start _ => start

theorem fold_more (h : FoldDepth Z B T) : FoldDepth Z B (FoldStep T B) :=
  fun C start step => step T (h C start step)

/-- Read back through every layer without the write or application rules. -/
theorem fold_extract (h : FoldDepth Z B T) : T → Z :=
  h (fun A => A → Z) (fun z => z) (fun _ read stored => read stored.1)

theorem fold_build (derive : Z → AtSolution B) (h : FoldDepth Z B T) : Z → T := by
  refine (h (fun A => (Z → A) ∧ (A → Z)) ⟨fun z => z,fun z => z⟩ ?_).1
  intro A pair
  have inst : A → AtSolution B := fun a => derive (pair.2 a)
  exact ⟨fun z => ⟨pair.1 z,derive z,inst,reapply A B inst,reapply A B,
      fun _ _ _ _ _ => observed_exact⟩,fun stored => pair.2 stored.1⟩

/-- A later record recovers the earlier application solely by applying
    the rule stored at that stage, without constructing a new solution. -/
theorem fold_use (record : hs_member K L (FoldStep Z B)) :
    AtSolution B ∧ Reapplied Z B := by
  obtain ⟨z,_,derive,_,applyAgain,_⟩ := hs_member_read record
  exact ⟨derive z,applyAgain derive⟩

#print axioms reapply
#print axioms fold_start
#print axioms fold_more
#print axioms fold_extract
#print axioms fold_build
#print axioms fold_use
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
