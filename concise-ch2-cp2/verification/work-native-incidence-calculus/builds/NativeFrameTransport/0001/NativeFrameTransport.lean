import NativeRelationSolution

/-! Coordinate transport along the actual direction and companion of any
signed input. Both maps preserve overlap and affine incidence. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.NativeIncidencePlane
open NativeSelection NativeCompletedScalarAlgebra NativeRelationSelection
open NativeCompletedPointGeometry (Point pairing pointAdd)
open NativeCompletedCompanionScalars (scalarAction)
open NativeJointSigned (Input direction partner direction_unit partner_unit partner_orthogonal
  reverse_orthogonal equal_of_frame phase_unit resolve_pairing)
variable {I : Type} {sign : Bool}

def frame (s : Input sign I) (x : Vec 2) : Vec 2 :=
  vector (pointAdd (scalarAction (x 0) (direction s)) (scalarAction (x 1) (partner s)))

def unframe (s : Input sign I) (x : Vec 2) : Vec 2 :=
  vec (pairing (direction s) (point x)) (pairing (partner s) (point x))

theorem frame_vec (s : Input sign I) (a b : Scalar) :
    frame s (vec a b)=vector (pointAdd (scalarAction a (direction s)) (scalarAction b (partner s))) :=
  rfl

theorem frame_pairing (s : Input sign I) (x : Vec 2) (p : Point) :
    pairing p (point (frame s x))=x 0*pairing p (direction s)+x 1*pairing p (partner s) := by
  rw [frame,point_vector]
  simp only [pairing,pointAdd,scalarAction]
  grind only

theorem frame_components (s : Input sign I) (x : Vec 2) :
    pairing (direction s) (point (frame s x))=x 0 ∧
    pairing (partner s) (point (frame s x))=x 1 := by
  have hu : pairing (direction s) (direction s)=1 := direction_unit s
  have hv : pairing (partner s) (partner s)=1 := partner_unit s
  rw [frame_pairing,frame_pairing,hu,hv,partner_orthogonal,
    reverse_orthogonal _ _ (partner_orthogonal s)]
  constructor <;> grind only

theorem unframe_frame (s : Input sign I) (x : Vec 2) : unframe s (frame s x)=x :=
  vec_ext _ _ (frame_components s x).1 (frame_components s x).2

theorem frame_unframe (s : Input sign I) (x : Vec 2) : frame s (unframe s x)=x := by
  have h : point (frame s (unframe s x))=point x :=
    equal_of_frame s _ _ (frame_components s (unframe s x)).1
      (frame_components s (unframe s x)).2
  exact (vector_point _).symm.trans ((congrArg vector h).trans (vector_point _))

theorem unframe_overlap (s : Input sign I) (x y : Vec 2) :
    overlap (unframe s x) (unframe s y)=overlap x y := by
  rw [overlap_two,overlap_pairing x y,
    resolve_pairing _ _ (direction_unit s) (phase_unit s)]
  change pairing (direction s) (point x)*star (pairing (direction s) (point y))+
    pairing (partner s) (point x)*star (pairing (partner s) (point y))=
    star (pairing (direction s) (point y))*pairing (direction s) (point x)+
    star (pairing (partner s) (point y))*pairing (partner s) (point x)
  grind only

theorem frame_overlap (s : Input sign I) (x y : Vec 2) :
    overlap (frame s x) (frame s y)=overlap x y := by
  rw [← unframe_overlap s (frame s x) (frame s y),unframe_frame,unframe_frame]

theorem frame_orthogonal (s : Input sign I) (x y : Vec 2) :
    orthogonal (frame s x) (frame s y) ↔ orthogonal x y := by
  unfold orthogonal
  rw [frame_overlap]

theorem unframe_orthogonal (s : Input sign I) (x y : Vec 2) :
    orthogonal (unframe s x) (unframe s y) ↔ orthogonal x y := by
  unfold orthogonal
  rw [unframe_overlap]

theorem frame_first (s : Input sign I) : frame s (vec 1 0)=vector (direction s) := by
  rw [frame_vec]
  apply congrArg vector
  apply Prod.ext <;> simp only [pointAdd,scalarAction] <;> grind only

theorem frame_second (s : Input sign I) : frame s (vec 0 1)=vector (partner s) := by
  rw [frame_vec]
  apply congrArg vector
  apply Prod.ext <;> simp only [pointAdd,scalarAction] <;> grind only

end Concise.NativeIncidencePlane
