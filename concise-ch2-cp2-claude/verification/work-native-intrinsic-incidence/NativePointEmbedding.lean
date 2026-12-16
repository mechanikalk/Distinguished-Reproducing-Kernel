import NativePointState
import NativeDiagramEquations

/-! Encode a signed input by the frame and its point-valued cells.
The axis moves with the frame, so both the arguments and the outputs
of all cells turn together. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra (Scalar star_zero)
open NativeSelection (Vec point vector point_vector vector_point generator generator_smul
  smul pairTrace_eq)
open NativeRelationSelection (orthogonal)
open NativeJointSigned (Input NKernel canonical content successor direction partner direction_next
  partner_next phase)
variable {I : Type} {sign : Bool}

def encodeState (s : Input sign I) : PointState (Vec 2) I :=
  ⟨first s,second s,fun i x => smul (content s i (point x)) (first s)⟩

def encodeKernel (s : Input sign I) (k : NKernel) (x y : Vec 2) :=
  smul (k (point x) (point y)) (first s)

private theorem second_turn (s : Input sign I) :
    Turn orthogonal (first s) (second s) (second s) (second (successor s)) := by
  apply (turn_iff (input_frame s) _ _).mpr
  have hp : second (successor s)=first s := congrArg vector (partner_next s)
  obtain ⟨_,hf,ho⟩ := (frame_iff _ _).mp (input_frame s)
  rw [hp]
  funext i
  rw [generator,pairTrace_eq,← NativeReturnObservations.overlap_star (first s) (second s),
    ho,hf,star_zero]
  grind only

theorem embedded (s : Input sign I) :
    Step orthogonal sign (encodeState s) (encodeKernel s (canonical sign))
      (encodeState (successor s)) := by
  have ht : Turn orthogonal (first s) (second s) (first s) (first (successor s)) :=
    (input_turn s _ _).mpr (direction_next s)
  refine ⟨input_frame s,fun x y => (signed_coordinate s x y _).mpr (canonical_eq sign x y),
    ht,second_turn s,?_⟩
  intro i x y hxy
  have hv : Turn orthogonal (first s) (second s) (vector (point x)) (vector (point y)) := by
    rw [vector_point,vector_point]
    exact hxy
  have hc : content (successor s) i (point y)=content s i (point x) := by
    rw [(input_turn s _ _).mp hv]
    exact carried s i (point x)
  apply (turn_iff (input_frame s) _ _).mpr
  change smul (content (successor s) i (point y)) (first (successor s)) =
    generator (first s) (second s) (smul (content s i (point x)) (first s))
  rw [hc,generator_smul,(turn_iff (input_frame s) _ _).mp ht]

private theorem encoded_axis_injective (s : Input sign I) {a b : Scalar}
    (h : smul a (first s)=smul b (first s)) : a=b := by
  apply ((inputChart s).axis_eq _ _).mp
  rw [input_axis,input_axis]
  exact h

theorem encodeState_injective {s t : Input sign I} (h : encodeState s=encodeState t) : s=t := by
  have he : first s=first t := congrArg PointState.e h
  have hf : second s=second t := congrArg PointState.f h
  have hd : direction s=direction t := congrArg point he
  have hp : phase s=phase t := by
    rw [← NativeAdmittedInputs.input_phase s,← NativeAdmittedInputs.input_phase t]
    unfold first at he
    unfold second at hf
    rw [he,hf]
  apply Subtype.ext
  refine Prod.ext (show s.val.1=t.val.1 from
    (show s.val.1=canonical sign from s.property.2.1).trans
      (show t.val.1=canonical sign from t.property.2.1).symm)
    (Prod.ext hp (Prod.ext hd ?_))
  funext i x
  have hv : smul (content s i (point (vector x))) (first s)=
      smul (content t i (point (vector x))) (first t) :=
    congrArg (fun q => q.cell i (vector x)) h
  rw [← he,point_vector] at hv
  exact encoded_axis_injective s hv

theorem encodeKernel_injective (s : Input sign I) {k g : NKernel}
    (h : encodeKernel s k=encodeKernel s g) : k=g := by
  funext x y
  exact encoded_axis_injective s (congrFun (congrFun h (vector x)) (vector y))

#print axioms embedded
#print axioms encodeState_injective
#print axioms encodeKernel_injective
end Concise.NativeIncidenceDiagram
