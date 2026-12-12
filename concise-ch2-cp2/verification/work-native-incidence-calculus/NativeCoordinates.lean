import NativeIncidenceGrid

/-! Recover the two coordinates and their sum using three pencils of incidence tests. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidencePlane.ChartMap
open NativeCompletedScalarAlgebra
variable {X : Type} {P : X → X → Prop} (C : ChartMap P)

private theorem star_unit_nonzero : star (1 : Scalar) ≠ 0 := by
  rw [star_one]
  exact Ne.symm zero_ne_one

theorem same_E (a b c d : Scalar) : Same P C.E (C.xy a b) (C.xy c d) ↔ a=c := by
  rw [E,C.same _ _ _ _ _ _ (.inl star_unit_nonzero),star_one,star_zero]
  grind only

theorem same_F (a b c d : Scalar) : Same P C.F (C.xy a b) (C.xy c d) ↔ b=d := by
  rw [F,C.same _ _ _ _ _ _ (.inr star_unit_nonzero),star_one,star_zero]
  grind only

theorem same_D (a b c d : Scalar) : Same P C.D (C.xy a b) (C.xy c d) ↔ a+b=c+d := by
  rw [D,C.same _ _ _ _ _ _ (.inl star_unit_nonzero),star_one]
  grind only

theorem corner (d : X) : Corner P C.E C.F d ↔ d=C.D := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy d
  change Same P C.E (C.xy 1 0) (C.xy a b) ∧ Same P C.F (C.xy 0 1) (C.xy a b) ↔
    C.xy a b=C.xy 1 1
  rw [C.same_E,C.same_F,C.xy_iff]
  grind only

theorem grid (a b : Scalar) (z : X) :
    Grid P C.E C.F (C.axisPoint a) (C.axisPoint b) z ↔ z=C.xy a b := by
  obtain ⟨c,d,rfl⟩ := C.exists_xy z
  constructor
  · rintro ⟨_,_,ha,q,w,hq,hw,hb,hd⟩
    rw [(C.corner q).mp hq] at hw
    obtain ⟨t,rfl⟩ := (C.diagonal w).mp hw
    rw [axisPoint,C.same_E] at ha hb
    rw [C.same_F] at hd
    exact (C.xy_iff _ _ _ _).mpr ⟨ha.symm,hd.trans hb.symm⟩
  · intro he
    rw [he]
    exact ⟨(C.axis _).mpr ⟨a,rfl⟩,(C.axis _).mpr ⟨b,rfl⟩,(C.same_E a 0 a b).mpr rfl,
      C.D,C.xy b b,(C.corner _).mpr rfl,(C.diagonal _).mpr ⟨b,rfl⟩,
      (C.same_E b 0 b b).mpr rfl,(C.same_F a b b b).mpr rfl⟩

end Concise.NativeIncidencePlane.ChartMap
