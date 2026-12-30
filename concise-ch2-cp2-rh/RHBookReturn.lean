import RHBook

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/-- Supply the lattice identification from the motions already present
    on the solution frame. -/
theorem frame_walk (X : Type) (Q : X → X → Prop) (e o f : X)
    (M D P : X → X → Prop) (i : X) (H : X → X → Prop)
    (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H) :
    ∀ x, Walk M H o x ↔ Gaussian Q e o i x := (number_layers w pin hi h).2.2.1

/-- The statements, their validity on a solution frame, the original
    record, and the exact rules for building and reading that record. -/
def AuditFacts (Z : Prop) (B : OnFrame) : Prop :=
  Z ∧ AtSolution B ∧ Book Z B ∧
  (Z → AtSolution B → Book Z B) ∧ (Book Z B → Z)

/-- Enlarge the existing record on its own witnesses. Keep the original
    application and both applications at each endpoint. The rule for
    writing each enlarged record comes from that endpoint's original record. -/
theorem book_return (Z : Prop) (B : OnFrame) (inst : AtSolution B)
    (book : Book Z B) : Book (AuditFacts Z B) B := by
  have facts : AuditFacts Z B := ⟨book_read Z B book,inst,book,model_book Z B,book_read Z B⟩
  obtain ⟨X,Q,e,o,f,M,D,P,i,H,K,L,Y,R,a,b,c,F,sp,reg,chart,w,root,ei,hi,reply,saved,cont⟩ :=
    id book
  obtain ⟨_,_,start⟩ := cont True K L True hs_course_start
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,write⟩ := hs_member_read start
  refine ⟨X,Q,e,o,f,M,D,P,i,H,K,L,Y,R,a,b,c,F,sp,reg,chart,w,root,ei,hi,reply,
    (write _).mp ⟨facts,(hs_member_read saved).2⟩,?_⟩
  intro W U V T path
  obtain ⟨live,read,record⟩ := cont W U V T path
  have old := hs_member_read record
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,again⟩ := id old
  exact ⟨live,read,(again _).mp ⟨facts,old.2⟩⟩

/-- Both inputs can be recovered from the enlarged record alone. -/
theorem return_read (Z : Prop) (B : OnFrame) (h : Book (AuditFacts Z B) B) :
    Z ∧ AtSolution B := by
  have facts := book_read (AuditFacts Z B) B h
  exact ⟨facts.1,facts.2.1⟩

/-- Apply the recorded construction rule to the two recovered inputs.
    This application does not project out the stored original book. -/
theorem return_replay (Z : Prop) (B : OnFrame) (h : Book (AuditFacts Z B) B) :
    Book Z B := by
  have facts := book_read (AuditFacts Z B) B h
  have inputs := return_read Z B h
  exact facts.2.2.2.1 inputs.1 inputs.2

theorem book_return_iff (Z : Prop) (B : OnFrame) :
    (Z ∧ AtSolution B) ↔ Book (AuditFacts Z B) B :=
  ⟨fun h => book_return Z B h.2 (model_book Z B h.1 h.2),return_read Z B⟩

#print axioms frame_walk
#print axioms AuditFacts
#print axioms book_return
#print axioms return_read
#print axioms return_replay
#print axioms book_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
