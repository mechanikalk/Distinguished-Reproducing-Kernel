import NativeInputDiagram
import NativeIncidenceVolume

/-! Read every signed output from the zero relation of any compact input.
The return equations use an area, a turn and transport of the sections.
Neither a candidate numerical kernel nor a candidate action is prescribed. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram
open NativeSelection (Vec vector point point_vector smul)
open NativeJointSigned (Input Family NState NKernel direction phase action content successor
  selected canonical seed)
open NativeIncidencePlane (frame_first frame_second frame_overlap ChartMap)
open NativeRelationSelection (Relation orthogonal)
open NativeCompletedPointGeometry (Point)
open NativeCompletedScalarAlgebra (Scalar)
variable {I : Type} {sign : Bool}

def Measures (Q : Relation 2) (s : Input sign I) (k : NKernel) :=
  ∀ x y, SignedVolume Q (first s) (second s) sign (vector x) (vector y)
    (smul (k x y) (first s))

def Advances (Q : Relation 2) (s : Input sign I) (k : NKernel) (out : NState I) :=
  out.1=k ∧ out.2.1=phase s ∧
    Turn Q (first s) (second s) (first s) (vector out.2.2.1) ∧
    ∀ i (x y : Point), Turn Q (first s) (second s) (vector x) (vector y) →
      out.2.2.2 i y=content s i x

def Equations (f : Family I) :=
  ∀ (t : Input true I) face (s : Input face I),
    Measures (inputRelation t) s (f.1 face) ∧
    Advances (inputRelation t) s (f.1 face) (f.2 face s)

theorem signed_coordinate (s : Input sign I) (x y : Vec 2) (a : Scalar) :
    SignedVolume orthogonal (first s) (second s) sign x y (smul a (first s)) ↔
      a=NativeSelection.kernel sign x y := by
  have he : (inputChart s).E=first s := frame_first s
  have hf : (inputChart s).F=second s := frame_second s
  rw [← input_axis s,← he,← hf]
  obtain ⟨p,q,rfl⟩ := (inputChart s).exists_xy x
  obtain ⟨r,t,rfl⟩ := (inputChart s).exists_xy y
  rw [signed_iff,ChartMap.axis_eq]
  change _ ↔ a=NativeSelection.profile sign 3
    (NativeSelection.overlap (NativeIncidencePlane.frame s (NativeSelection.vec p q))
      (NativeIncidencePlane.frame s (NativeSelection.vec r t)))
  rw [frame_overlap,NativeSelection.overlap_two]
  rfl

theorem measures_iff (s : Input sign I) (k : NKernel) :
    Measures orthogonal s k ↔ k=canonical sign := by
  have he (x y : Point) : NativeSelection.kernel sign (vector x) (vector y)=canonical sign x y := by
    rw [← canonical_eq,point_vector,point_vector]
  constructor
  · intro h
    funext x y
    exact ((signed_coordinate s _ _ _).mp (h x y)).trans (he x y)
  · rintro rfl x y
    exact (signed_coordinate s _ _ _).mpr (he x y).symm

theorem advances_iff (s : Input sign I) (out : NState I) :
    Advances orthogonal s (canonical sign) out ↔ out=(successor s).val := by
  constructor
  · rintro ⟨hk,hd,ht,hc⟩
    have hu : out.2.2.1=action s (direction s) := (input_turn s _ _).mp ht
    have hx : (successor s).val.1=canonical sign := (successor s).property.2.1
    refine Prod.ext (hk.trans hx.symm) (Prod.ext (hd.trans (NativeJointSigned.phase_next s).symm)
      (Prod.ext (hu.trans (NativeJointSigned.direction_next s).symm) ?_))
    funext i y
    obtain ⟨x,rfl⟩ := onto_action s y
    exact (hc i x _ ((input_turn s _ _).mpr rfl)).trans (carried s i x).symm
  · rintro rfl
    refine ⟨(successor s).property.2.1,NativeJointSigned.phase_next s,
      (input_turn s _ _).mpr (NativeJointSigned.direction_next s),?_⟩
    intro i x y ht
    obtain rfl := (input_turn s _ _).mp ht
    exact carried s i x

theorem equations_iff (f : Family I) : Equations f ↔ f=selected I := by
  constructor
  · intro h
    have he (face : Bool) (s : Input face I) :
        f.1 face=canonical face ∧ f.2 face s=(successor s).val := by
      have hh := h (seed true I) face s
      rw [input_relation,measures_iff] at hh
      exact ⟨hh.1,(advances_iff s _).mp (hh.1 ▸ hh.2)⟩
    exact Prod.ext (funext fun face => (he face (seed face I)).1)
      (funext fun face => funext fun s => (he face s).2)
  · rintro rfl t face s
    rw [input_relation]
    exact ⟨(measures_iff s _).mpr rfl,(advances_iff s _).mpr rfl⟩

theorem unique (I : Type) :
    ∃ f : Family I, Equations f ∧ ∀ g, Equations g → g=f :=
  ⟨selected I,(equations_iff _).mpr rfl,fun _ h => (equations_iff _).mp h⟩

#print axioms equations_iff
end Concise.NativeIncidenceDiagram
