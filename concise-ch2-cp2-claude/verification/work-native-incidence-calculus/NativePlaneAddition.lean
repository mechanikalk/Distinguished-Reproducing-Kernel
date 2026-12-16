import NativePlaneKernels

/-! Addition of points uses the two coordinate projections of the grid.
The operation obtained for a solution agrees in every signed input frame. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidencePlane
open NativeSelection NativeCompletedScalarAlgebra NativeRelationSelection
open NativeJointSigned (Family Input direction partner)
open NativeCompletedPointGeometry (pointAdd)
open NativeCompletedCompanionScalars (scalarAction)
variable {X : Type}

def AddPoint (P : X → X → Prop) (e f x y z : X) : Prop :=
  ∃ a b c d u v, Grid P e f a b x ∧ Grid P e f c d y ∧
    Plus P e f a c u ∧ Plus P e f b d v ∧ Grid P e f u v z

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

theorem addPoint (a b c d : Scalar) (z : X) :
    AddPoint P C.E C.F (C.xy a b) (C.xy c d) z ↔ z=C.xy (a+c) (b+d) := by
  constructor
  · rintro ⟨p,q,r,t,u,v,hx,hy,hu,hv,hz⟩
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hy
    obtain rfl := (C.plus _ _ _).mp hu
    obtain rfl := (C.plus _ _ _).mp hv
    exact (C.grid _ _ _).mp hz
  · rintro rfl
    exact ⟨_,_,_,_,_,_,(C.grid _ _ _).mpr rfl,(C.grid _ _ _).mpr rfl,
      (C.plus _ _ _).mpr rfl,(C.plus _ _ _).mpr rfl,(C.grid _ _ _).mpr rfl⟩

theorem addPoint_unique (x y : X) :
    ∃ z, AddPoint P C.E C.F x y z ∧ ∀ w, AddPoint P C.E C.F x y w → w=z := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  exact ⟨_,(C.addPoint _ _ _ _ _).mpr rfl,fun w => (C.addPoint _ _ _ _ w).mp⟩

end ChartMap

variable {I : Type} {face : Bool} (f : Family I) (hf : Equations f) (s : Input face I)

include hf in
theorem actual_add (x y z : Vec 2) :
    AddPoint (zeroSet f) (vector (direction s)) (vector (partner s)) x y z ↔
      z=vector (pointAdd (point x) (point y)) := by
  rw [← actual_E f hf s,← actual_F f hf s]
  obtain ⟨a,b,rfl⟩ := (actualChart f hf s).exists_xy x
  obtain ⟨c,d,rfl⟩ := (actualChart f hf s).exists_xy y
  rw [ChartMap.addPoint]
  have h : frame s (vec (a+c) (b+d)) =
      vector (pointAdd (point (frame s (vec a b))) (point (frame s (vec c d)))) := by
    rw [frame_vec,frame_vec,frame_vec,point_vector,point_vector]
    apply congrArg vector
    apply Prod.ext <;> simp only [pointAdd,scalarAction] <;> grind only
  exact iff_of_eq (congrArg (fun w => z=w) h)

include hf in
theorem actual_add_independent {other : Bool} (t : Input other I) (x y z : Vec 2) :
    AddPoint (zeroSet f) (vector (direction s)) (vector (partner s)) x y z ↔
    AddPoint (zeroSet f) (vector (direction t)) (vector (partner t)) x y z :=
  (actual_add f hf s x y z).trans (actual_add f hf t x y z).symm

end Concise.NativeIncidencePlane
