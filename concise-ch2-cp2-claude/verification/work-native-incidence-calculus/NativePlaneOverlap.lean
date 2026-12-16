import NativePlaneArithmetic

/-! The pairing graph uses incidence with two marks. Grid recovers the two
coordinates of each input, and the arithmetic graphs combine them on the axis. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidencePlane
open NativeCompletedScalarAlgebra
variable {X : Type}

def Pairing (P : X → X → Prop) (e f x y z : X) : Prop :=
  ∃ a b c d u v r t, Grid P e f a b x ∧ Grid P e f c d y ∧
    Conjugate P e f c u ∧ Conjugate P e f d v ∧
    Times P e f a u r ∧ Times P e f b v t ∧ Plus P e f r t z

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

theorem grid_xy (a b : Scalar) (x y : X) :
    Grid P C.E C.F x y (C.xy a b) ↔ x=C.axisPoint a ∧ y=C.axisPoint b := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := (C.axis _).mp h.1
    obtain ⟨v,rfl⟩ := (C.axis _).mp h.2.1
    obtain ⟨rfl,rfl⟩ := (C.xy_iff _ _ _ _).mp ((C.grid _ _ _).mp h)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact (C.grid _ _ _).mpr rfl

theorem pairing (a b c d : Scalar) (z : X) :
    Pairing P C.E C.F (C.xy a b) (C.xy c d) z ↔ z=C.axisPoint (a*star c+b*star d) := by
  constructor
  · rintro ⟨p,q,r,t,u,v,h,k,hx,hy,hu,hv,hh,hk,hz⟩
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hy
    obtain rfl := (C.conjugate _ _).mp hu
    obtain rfl := (C.conjugate _ _).mp hv
    obtain rfl := (C.times _ _ _).mp hh
    obtain rfl := (C.times _ _ _).mp hk
    exact (C.plus _ _ _).mp hz
  · rintro rfl
    exact ⟨_,_,_,_,_,_,_,_,(C.grid _ _ _).mpr rfl,(C.grid _ _ _).mpr rfl,
      (C.conjugate _ _).mpr rfl,(C.conjugate _ _).mpr rfl,
      (C.times _ _ _).mpr rfl,(C.times _ _ _).mpr rfl,(C.plus _ _ _).mpr rfl⟩

theorem pairing_unique (x y : X) :
    ∃ z, Pairing P C.E C.F x y z ∧ ∀ w, Pairing P C.E C.F x y w → w=z := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  exact ⟨_,(C.pairing _ _ _ _ _).mpr rfl,fun w => (C.pairing _ _ _ _ w).mp⟩

theorem anisotropy (x o : X) (ho : Origin P o) : Pairing P C.E C.F x x o ↔ x=o := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  rw [(C.origin _).mp ho,C.pairing,C.axis_eq]
  constructor
  · intro h
    have he := NativeCompletedDatumBridge.point_anisotropy (a,b) (by
      change star a*a+star b*b=0
      grind only)
    exact (C.xy_iff a b 0 0).mpr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · intro h
    obtain ⟨rfl,rfl⟩ := (C.xy_iff a b 0 0).mp h
    grind only

/-- Every nonzero axis point admits exactly one reciprocal. The same
point gives the marked unit in both multiplication orders. -/
theorem inverse_laws (x : X) (hx : Radial P C.E x) :
    ¬ Origin P x ↔ ∃ y, Inverse P C.E C.F x y ∧ Times P C.E C.F x y C.E ∧
      Times P C.E C.F y x C.E ∧ ∀ z, Inverse P C.E C.F x z → z=y := by
  obtain ⟨a,rfl⟩ := (C.axis _).mp hx
  rw [C.origin,C.axis_eq]
  constructor
  · intro hn
    have hi := (C.inverse a _).mpr ⟨hn,rfl⟩
    exact ⟨_,hi,hi,(C.times _ _ _).mpr ((C.axis_eq 1 _).mpr
      (NativeCauchyScalarInverse.inverse_mul_cancel a hn).symm),
      fun z hz => ((C.inverse _ z).mp hz).2⟩
  · rintro ⟨y,hy,_⟩
    exact ((C.inverse _ _).mp hy).1

end ChartMap
end Concise.NativeIncidencePlane
