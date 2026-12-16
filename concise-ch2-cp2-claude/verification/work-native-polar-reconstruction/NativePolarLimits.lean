import NativePolarStreams
import NativePolarSquareBound

/-! The tolerance test gives precisely the original notion of convergence.
For finite drawings, a limit is forced even before any map from scalars
to the axis has been supplied as data. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap)
open NativeCauchyScalars (Sequence embed ofSequence imag sequenceAdd sequenceMul sequenceStar)
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalarCompleteness (Converges representative_converges limit_unique)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)

theorem approaches_iff (a : Nat → Scalar) (x : Scalar) :
    Approaches Q C.E C.F (C.axisPoint imag) (fun n => C.axisPoint (a n)) (C.axisPoint x) ↔
      Converges a x := by
  constructor
  · intro h ε he
    obtain ⟨N,hN⟩ := h (ε/2) (by grind only)
    refine ⟨N,fun n hn => ?_⟩
    rcases hN n hn with hh|hh
    · rw [(C.axis_eq _ _).mp hh]
      exact NativeCauchyScalarCompleteness.close_refl _ _ he
    · exact close_above_inside (by grind only) ((chart_near C _ _ _).mp hh)
  · intro h ε he
    obtain ⟨N,hN⟩ := h ε he
    exact ⟨N,fun n hn => .inr ((chart_near C _ _ _).mpr (inside_of_close (hN n hn)))⟩

theorem chart_limit {a : Sequence} {u : Nat → X}
    (hu : Stream Q C.E C.F (C.axisPoint imag) a u) (x : X) :
    Approaches Q C.E C.F (C.axisPoint imag) u x ↔ x=C.axisPoint (ofSequence a) := by
  have eq : u=(fun n => C.axisPoint (embed (a.values n))) := funext ((chart_stream C _ _).mp hu)
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (C.axis _).mp (approaches_axis C hu h)
    rw [eq] at h
    have ht := (approaches_iff C _ _).mp h
    exact congrArg C.axisPoint (limit_unique ht (representative_converges a))
  · rintro rfl
    rw [eq]
    exact (approaches_iff C _ _).mpr (representative_converges a)

theorem chart_arrives {a : Sequence} {u : Nat → X} {x : X}
    (h : Arrives Q C.E C.F (C.axisPoint imag) a u x) : x=C.axisPoint (ofSequence a) :=
  (chart_limit C h.1 _).mp h.2

theorem chart_limits : AxisLimits Q C.E C.F (C.axisPoint imag) := by
  constructor
  · intro a u hu
    exact ⟨_,(chart_limit C hu _).mpr rfl⟩
  · intro a u x y hx hy
    exact (chart_arrives C hx).trans ((chart_limit C hx.1 _).mp hy).symm
  · intro x hx
    obtain ⟨t,rfl⟩ := (C.axis _).mp hx
    obtain ⟨a,rfl⟩ := Quotient.exists_rep t
    have hu := (chart_stream C a (fun n => C.axisPoint (embed (a.values n)))).mpr (fun _ => rfl)
    exact ⟨_,_,hu,(chart_limit C hu _).mpr rfl⟩
  · intro a b c u v w x y z hx hy hz hp
    have hw : Stream Q C.E C.F (C.axisPoint imag) (sequenceAdd a b) w :=
      fun n => (hx.1 n).add (hy.1 n) (hp n)
    rw [chart_arrives C hx,chart_arrives C hy,(chart_limit C hw _).mp hz.2]
    exact (C.plus _ _ _).mpr rfl
  · intro a b c u v w x y z hx hy hz hp
    have hw : Stream Q C.E C.F (C.axisPoint imag) (sequenceMul a b) w :=
      fun n => (hx.1 n).mul (hy.1 n) (hp n)
    rw [chart_arrives C hx,chart_arrives C hy,(chart_limit C hw _).mp hz.2]
    exact (C.times _ _ _).mpr rfl
  · intro a b u v x y hx hy hc
    have hv : Stream Q C.E C.F (C.axisPoint imag) (sequenceStar a) v := by
      intro n
      have hn := hc n
      rw [(chart_stream C a u).mp hx.1 n] at hn
      exact (chart_written C _ _).mpr ((C.conjugate _ _).mp hn)
    rw [chart_arrives C hx,(chart_limit C hv _).mp hy.2]
    exact (C.conjugate _ _).mpr rfl

#print axioms approaches_iff
#print axioms chart_limits
end Concise.NativeIncidenceDiagram
