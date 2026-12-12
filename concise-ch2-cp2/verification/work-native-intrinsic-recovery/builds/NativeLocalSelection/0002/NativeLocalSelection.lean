import NativeLocalDirect

/-! Transfer the new criterion to the earlier candidate search. The
incidence construction and direct algebra precede this corollary. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeRelationSelection (orthogonal)
open NativeFourFamilySearch (Candidate Search)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
universe u

theorem Three.joint (h : Three Q e f i) : TransferBook.Joint Q e f i :=
  repairs_joint.mp (three_iff.mp h)

theorem Three.foundations (h : Three Q e f i) :
    Foundations Q e f ∧ Journal.meaning Q e f i 26 ∧ Journal.meaning Q e f i 27 ∧
    Journal.meaning Q e f i 28 ∧ CodeAgreement Q e f :=
  h.joint.foundations

theorem Three.dimension (h : Three Q e f i) :
    Nonempty (Relabel (@orthogonal 2) Q) ∧ ∀ m, Relabel (@orthogonal m) Q → m=2 :=
  (TransferBook.repairs_iff.mpr h.joint).dimension

theorem row_dimension (h : LocalData Q e f i) :
    Nonempty (Relabel (@orthogonal 2) (RowRelation Q)) ∧
      ∀ m, Relabel (@orthogonal m) (RowRelation Q) → m=2 :=
  (on_rows h).three.dimension

def Admits (m : Nat) :=
  ∃ k j, (∃ e f i, Three (Incidence k) e f i ∧ JointSecants (Incidence k) e f k j) ∧
    Incidence k=(@orthogonal m)

theorem admits_iff (m : Nat) : Admits m ↔ MotionReturn m := by
  constructor
  · rintro ⟨k,j,⟨e,f,i,g,w⟩,h⟩
    exact ⟨k,j,⟨e,f,i,local_motion.mp g.ground,w⟩,h⟩
  · rintro ⟨k,j,⟨e,f,i,g,w⟩,h⟩
    exact ⟨k,j,⟨e,f,i,three_chart.mpr g.chart,w⟩,h⟩

theorem dimension (m : Nat) : Admits m ↔ m=2 := (admits_iff m).trans (motion_dimension m)

theorem selection (c : Candidate) : Search.{u} Admits c ↔ c=.complex 2 := by
  have eq : Admits=MotionReturn := funext fun m => propext (admits_iff m)
  rw [eq]
  exact motion_selection c

#print axioms Admits
#print axioms Three.foundations
#print axioms Three.dimension
#print axioms row_dimension
#print axioms selection
end Concise.NativeIncidenceDiagram.LocalBook
