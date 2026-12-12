import NativeUnmarkedSelection
import NativeCarriedContents

/-! Recover a relation from a compact input and identify, on that
relation, the two given points and the entire signed transport graph. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeSelection (Vec vector point point_vector vector_point point_generator
  generator overlap_pairing smul kernel)
open NativeJointSigned (Input direction partner direction_unit partner_unit partner_orthogonal
  reverse_orthogonal action canonical)
open NativeIncidencePlane (ChartMap frame unframe frame_unframe unframe_frame
  frame_orthogonal frame_first frame_second frame_overlap)
open NativeRelationSelection (Relation orthogonal)
open NativeCompletedScalarAlgebra (Scalar)
open NativeCompletedPointGeometry (Point)
variable {I : Type} {sign : Bool}

def inputRelation (t : Input true I) : Relation 2 := fun x y => t.val.1 (point x) (point y)=(0 : Scalar)

def first (s : Input sign I) := vector (direction s)
def second (s : Input sign I) := vector (partner s)

theorem canonical_eq (face : Bool) (x y : Vec 2) :
    canonical face (point x) (point y)=kernel face x y :=
  (NativeSelection.point_kernel _ _ _).symm

theorem input_relation (t : Input true I) : inputRelation t=orthogonal := by
  funext x y
  apply propext
  unfold inputRelation
  rw [show t.val.1=canonical true from t.property.2.1,canonical_eq]
  exact NativeReturnObservations.power_zero _ 2

theorem input_frame (s : Input sign I) : Frame orthogonal (first s) (second s) := by
  rw [frame_iff,overlap_pairing,overlap_pairing,overlap_pairing]
  simp only [first,second,point_vector]
  exact ⟨direction_unit s,partner_unit s,reverse_orthogonal _ _ (partner_orthogonal s)⟩

theorem input_turn (s : Input sign I) (x y : Point) :
    Turn orthogonal (first s) (second s) (vector x) (vector y) ↔ y=action s x := by
  rw [turn_iff (input_frame s)]
  have he : point (generator (first s) (second s) (vector x))=action s x := by
    rw [point_generator,first,second,point_vector,point_vector,point_vector]
    rfl
  exact ⟨fun h => (point_vector y).symm.trans ((congrArg point h).trans he),
    fun h => (congrArg vector (h.trans he.symm)).trans (vector_point _)⟩

noncomputable def inputChart (s : Input sign I) : ChartMap (@orthogonal 2) where
  atPoint := frame s
  onto x := ⟨unframe s x 0,unframe s x 1,frame_unframe s x⟩
  inj := by
    intro x y he
    exact (unframe_frame s x).symm.trans ((congrArg (unframe s) he).trans (unframe_frame s y))
  incidence := frame_orthogonal s

theorem input_axis (s : Input sign I) (a : Scalar) :
    (inputChart s).axisPoint a=smul a (first s) := by
  change frame s (NativeSelection.vec a 0)=_
  rw [NativeIncidencePlane.frame_vec]
  apply NativeSelection.vec_ext <;>
    simp only [NativeCompletedPointGeometry.pointAdd,NativeCompletedCompanionScalars.scalarAction,
      first,smul,vector]
  · change a*(direction s).1+0*(partner s).1=a*(direction s).1
    grind only
  · change a*(direction s).2+0*(partner s).2=a*(direction s).2
    grind only

end Concise.NativeIncidenceDiagram
