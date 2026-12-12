import NativeStepTransfer

/-! On the marked chart, diagonal parallels are level sets of the
coordinate sum. The unit translation preserves these level sets as a
family. The vertical shear preserves the determinant of each pair. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Plus)
open NativeCompletedScalarAlgebra (Scalar)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)

theorem chart_across (a b c d : Scalar) :
    Across Q C.E C.F (C.axisPoint a) (C.axisPoint b) (C.axisPoint c) (C.axisPoint d) ↔
      a+b=c+d := by
  simp only [Across,C.grid,C.corner]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,h⟩
    exact (C.same_D a b c d).mp h
  · exact fun h => ⟨_,_,_,rfl,rfl,rfl,(C.same_D _ _ _ _).mpr h⟩

theorem chart_ray_pair (a b c d : Scalar) :
    RayPair Q C.E C.F (C.axisPoint a) (C.axisPoint b) (C.axisPoint c) (C.axisPoint d) ↔
      a*d=b*c := by
  simp only [RayPair,C.grid]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact (C.radial a b c d).mp h
  · exact fun h => ⟨_,_,rfl,rfl,(C.radial _ _ _ _).mpr h⟩

theorem chart_transversal : Transversal Q C.E C.F := by
  constructor
  · intro x y z hx hy hz
    obtain ⟨a,rfl⟩ := (C.axis _).mp hx
    obtain ⟨b,rfl⟩ := (C.axis _).mp hy
    obtain ⟨c,rfl⟩ := (C.axis _).mp hz
    refine ⟨C.axisPoint (a+b-c),fun t => ⟨fun h => ?_,?_⟩⟩
    · obtain ⟨d,rfl⟩ := (C.axis _).mp h.axes.2.2.2
      rw [chart_across] at h
      exact (C.axis_eq _ _).mpr (by grind only)
    · rintro rfl
      exact (chart_across C _ _ _ _).mpr (by grind only)
  · intro x y z w h
    obtain ⟨a,rfl⟩ := (C.axis _).mp h.axes.1
    obtain ⟨b,rfl⟩ := (C.axis _).mp h.axes.2.1
    obtain ⟨c,rfl⟩ := (C.axis _).mp h.axes.2.2.1
    obtain ⟨d,rfl⟩ := (C.axis _).mp h.axes.2.2.2
    rw [chart_across] at h ⊢
    grind only

theorem chart_rise : Rise Q C.E C.F := by
  refine ⟨fun x y => Plus Q C.E C.F x C.E y,?_,?_,?_⟩
  · intro o ho
    rw [(C.origin _).mp ho]
    exact (C.plus 0 1 _).mpr ((C.axis_eq _ _).mpr (by grind only))
  · intro x hx
    obtain ⟨a,rfl⟩ := (C.axis _).mp hx
    exact ⟨_,(C.plus a 1 _).mpr rfl⟩
  · intro x y z w u v h hu hv
    obtain ⟨a,rfl⟩ := (C.axis _).mp h.axes.1
    obtain ⟨b,rfl⟩ := (C.axis _).mp h.axes.2.1
    obtain ⟨c,rfl⟩ := (C.axis _).mp h.axes.2.2.1
    obtain ⟨d,rfl⟩ := (C.axis _).mp h.axes.2.2.2
    rw [(C.plus b 1 _).mp hu,(C.plus d 1 _).mp hv,chart_across]
    rw [chart_across] at h
    grind only

theorem chart_shear : Shear Q C.E C.F := by
  intro o y z w u v ho hu hv h
  obtain ⟨b,rfl⟩ := (C.axis _).mp hu.axes.2.1
  obtain ⟨c,rfl⟩ := (C.axis _).mp hv.axes.1
  obtain ⟨d,rfl⟩ := (C.axis _).mp hv.axes.2.1
  obtain ⟨s,rfl⟩ := (C.axis _).mp hu.axes.2.2.2
  obtain ⟨t,rfl⟩ := (C.axis _).mp hv.axes.2.2.2
  obtain rfl := (C.origin _).mp ho
  have h₁ := (chart_across C 1 b 0 s).mp hu
  have h₂ := (chart_across C c d 0 t).mp hv
  have h₃ := (chart_ray_pair C 1 b c d).mp h
  exact (chart_ray_pair C 1 s c t).mpr (by grind only)

theorem chart_moves : PencilMoves Q C.E C.F :=
  ⟨chart_leanPencils C,chart_transversal C,chart_rise C,chart_shear C⟩

#print axioms chart_across
#print axioms chart_ray_pair
#print axioms chart_transversal
#print axioms chart_rise
#print axioms chart_shear
#print axioms chart_moves
end Concise.NativeIncidenceDiagram
