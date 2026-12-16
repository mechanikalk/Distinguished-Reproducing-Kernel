import NativePlaneOverlap
import NativePlanePowers
import NativeActualChart

/-! Kernel values as points on the marked axis. The reciprocal graph
extends genuine inversion by assigning the origin to the origin. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidencePlane
open NativeSelection NativeCompletedScalarAlgebra NativeRelationSelection
open NativeJointSigned (Family Input direction partner)
variable {X : Type}

def Reciprocal (P : X → X → Prop) (e f a z : X) : Prop :=
  (Origin P a ∧ Origin P z) ∨ Inverse P e f a z

def KernelGraph (P : X → X → Prop) (e f : X) (sign : Bool) (x y z : X) : Prop :=
  ∃ r w, Pairing P e f x y r ∧
    if sign then Plus P e f e r w ∧ Power P e f w 3 z
    else Difference P e f e r w ∧ ∃ d, Power P e f w 3 d ∧ Reciprocal P e f d z

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

theorem reciprocal (a : Scalar) (z : X) :
    Reciprocal P C.E C.F (C.axisPoint a) z ↔ z=C.axisPoint a⁻¹ := by
  rw [Reciprocal,C.origin,C.axis_eq,C.origin,C.inverse]
  by_cases h : a=0
  · rw [h,show (0 : Scalar)⁻¹=0 from NativeCauchyScalarInverse.inverse_zero]
    simp
  · simp [h]

theorem reciprocal_zero (a z : X) (ha : Origin P a) :
    Reciprocal P C.E C.F a z ↔ Origin P z := by
  rw [(C.origin _).mp ha,C.reciprocal,C.origin,
    show (0 : Scalar)⁻¹=0 from NativeCauchyScalarInverse.inverse_zero]

theorem reciprocal_nonzero (a z : X) (ha : Radial P C.E a) (hn : ¬ Origin P a) :
    Reciprocal P C.E C.F a z ↔ Times P C.E C.F a z C.E ∧ Times P C.E C.F z a C.E := by
  obtain ⟨y,_,hl,hr,hu⟩ := (C.inverse_laws a ha).mp hn
  constructor
  · intro h
    rw [hu z (h.resolve_left (fun h₀ => hn h₀.1))]
    exact ⟨hl,hr⟩
  · exact fun h => .inr h.1

theorem kernel_graph (sign : Bool) (a b c d : Scalar) (z : X) :
    KernelGraph P C.E C.F sign (C.xy a b) (C.xy c d) z ↔
      z=C.axisPoint (profile sign 3 (a*star c+b*star d)) := by
  cases sign
  · constructor
    · rintro ⟨r,w,hr,hw,t,ht,hz⟩
      obtain rfl := (C.pairing _ _ _ _ _).mp hr
      obtain rfl := (C.difference 1 _ _).mp hw
      obtain rfl := (C.power _ _ _).mp ht
      exact (C.reciprocal _ _).mp hz
    · rintro rfl
      exact ⟨_,_,(C.pairing _ _ _ _ _).mpr rfl,(C.difference 1 _ _).mpr rfl,
        _,(C.power _ 3 _).mpr rfl,(C.reciprocal _ _).mpr rfl⟩
  · constructor
    · rintro ⟨r,w,hr,hw,hz⟩
      obtain rfl := (C.pairing _ _ _ _ _).mp hr
      obtain rfl := (C.plus 1 _ _).mp hw
      exact (C.power _ 3 _).mp hz
    · rintro rfl
      exact ⟨_,_,(C.pairing _ _ _ _ _).mpr rfl,(C.plus 1 _ _).mpr rfl,
        (C.power _ 3 _).mpr rfl⟩

theorem kernel_unique (sign : Bool) (x y : X) :
    ∃ z, KernelGraph P C.E C.F sign x y z ∧ ∀ w, KernelGraph P C.E C.F sign x y w → w=z := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  exact ⟨_,(C.kernel_graph _ _ _ _ _ _).mpr rfl,fun w => (C.kernel_graph _ _ _ _ _ w).mp⟩

theorem compact_zero (x y o : X) (ho : Origin P o) :
    KernelGraph P C.E C.F true x y o ↔ P x y := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  rw [(C.origin _).mp ho,C.kernel_graph,C.axis_eq,C.incident,eq_comm]
  exact NativeReturnObservations.power_zero _ 2

end ChartMap

variable {I : Type} {face : Bool} (f : Family I) (hf : Equations f) (s : Input face I)

theorem actual_kernel (sign : Bool) (x y z : Vec 2) :
    KernelGraph (zeroSet f) (vector (direction s)) (vector (partner s)) sign x y z ↔
      z=(actualChart f hf s).axisPoint (kernel sign x y) := by
  rw [← actual_E f hf s,← actual_F f hf s]
  obtain ⟨a,b,rfl⟩ := (actualChart f hf s).exists_xy x
  obtain ⟨c,d,rfl⟩ := (actualChart f hf s).exists_xy y
  rw [ChartMap.kernel_graph]
  change _ ↔ z=(actualChart f hf s).axisPoint
    (profile sign 3 (overlap (frame s (vec a b)) (frame s (vec c d))))
  rw [frame_overlap,overlap_two]
  rfl

theorem actual_view (sign : Bool) (x y z : Vec 2) :
    KernelGraph (zeroSet f) (vector (direction s)) (vector (partner s)) sign x y z ↔
      z=(actualChart f hf s).axisPoint (view f sign x y) := by
  obtain ⟨_,hd,g,hg,hk⟩ := reproduced f hf s
  rw [actual_kernel f hf s,hk,(hd _).mp hg]
  rfl

include hf in
theorem actual_compact_zero (x y : Vec 2) :
    KernelGraph (zeroSet f) (vector (direction s)) (vector (partner s)) true x y (vec 0 0) ↔
      zeroSet f x y := by
  rw [← actual_E f hf s,← actual_F f hf s]
  exact (actualChart f hf s).compact_zero x y _ (((actualChart f hf s).origin _).mpr
    (actual_origin f hf s).symm)

end Concise.NativeIncidencePlane
