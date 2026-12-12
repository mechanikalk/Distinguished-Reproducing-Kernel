import NativePlaneKernels
import NativeIncidenceArchive

/-! A numeral starts at the origin and takes one marked unit step at a time.
Reading a natural singleton at the origin identifies its unique numeral. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeIncidencePlane
open NativeCompletedScalarAlgebra NativeSelection NativeRelationSelection
open NativeSignedMembership (naturalSection scalarSection natural_injective read_scalar)
open NativeJointSigned (Family Input direction partner content)
open NativeCompletedPointGeometry (origin)
variable {X : Type}

def Numeral (P : X → X → Prop) (e f : X) : Nat → X → Prop
  | 0, z => Origin P z
  | n+1, z => ∃ w, Numeral P e f n w ∧ Plus P e f w e z

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

theorem numeral (n : Nat) (z : X) :
    Numeral P C.E C.F n z ↔ z=C.axisPoint (n : Scalar) := by
  induction n generalizing z with
  | zero => exact C.origin z
  | succ n ih =>
    have hs : ((n+1 : Nat) : Scalar)=(n : Scalar)+1 := NativeCauchyScalars.natValue_succ n
    rw [Numeral,hs]
    constructor
    · rintro ⟨w,hw,h⟩
      rw [(ih _).mp hw] at h
      exact (C.plus _ 1 _).mp h
    · rintro rfl
      exact ⟨_,(ih _).mpr rfl,(C.plus _ 1 _).mpr rfl⟩

theorem numeral_axis (k n : Nat) :
    Numeral P C.E C.F k (C.axisPoint (n : Scalar)) ↔ k=n := by
  rw [C.numeral,C.axis_eq]
  constructor
  · intro h
    exact natural_injective (face:=true) (congrArg (scalarSection true) h.symm)
  · rintro rfl
    rfl

theorem numeral_injective {k n : Nat} {z : X}
    (hk : Numeral P C.E C.F k z) (hn : Numeral P C.E C.F n z) : k=n := by
  rw [(C.numeral _ _).mp hn] at hk
  exact (C.numeral_axis _ _).mp hk

theorem numeral_unique (n : Nat) :
    ∃ z, Numeral P C.E C.F n z ∧ ∀ w, Numeral P C.E C.F n w → w=z :=
  ⟨_,(C.numeral n _).mpr rfl,fun w => (C.numeral n w).mp⟩

end ChartMap

variable {I : Type} {sign : Bool} (f : Family I) (hf : Equations f) (s : Input sign I)

theorem actual_numeral (i : I) {n : Nat} (h : content s i=naturalSection sign n) (k : Nat) :
    Numeral (zeroSet f) (vector (direction s)) (vector (partner s)) k
      ((actualChart f hf s).axisPoint (content s i origin)) ↔ k=n := by
  rw [← actual_E f hf s,← actual_F f hf s,h,naturalSection,read_scalar]
  exact (actualChart f hf s).numeral_axis k n

end Concise.NativeIncidencePlane
