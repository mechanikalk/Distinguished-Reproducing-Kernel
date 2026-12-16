import NativeGenerationCriteria

/-! Carry the new proofs as consequences at every supported level.
The sweep remains visible wherever frame mobility is used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation
open Projective (metric)

structure GenerationReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : DirectionReport Q e f i
  plane : Sweep Q e ↔ Generation.Planar Q e f
  proportion : ∀ b x y q t, Measure Q e b x y q t ↔ metric Q e b x y q t
  orientation : Sweep Q e → ∃ j, Opposite Q e f i j ∧ i≠j ∧
    ∀ A, Produced Q e A → ∀ x, Equator A x ↔ x=i ∨ x=j
  read : Sweep Q e → ∀ A, Produced Q e A →
    FromReading Q e A ∧ Equator A i ∧ ∀ b, Verified (Flow.Signed A b)
  labels : Sweep Q e → ∀ F, Curve Q e F ↔ ∀ x z, F x z ↔ Cube Q e x z
  table : Sweep Q e → ∀ K b, (Calibration Q e K b ↔ Agree K (Dual Q e b)) ∧
    (Calibration Q e K b → Verified K ∧ Computation (ReadQ K) ∧ Computation (ReadS K))

theorem generation_report (h : Three Q e f i) : GenerationReport Q e f i := by
  have prev := direction_report h
  have p := prev.prior.initial.basic.panel
  have t := prev.prior.initial.turning
  have move (s : Sweep Q e) := prev.mobile.mpr (prev.sweep.mp s)
  refine ⟨prev,⟨fun s => planar_iff.mpr (move s).plane,fun g => g.sweep⟩,measure_iff p,?_,?_,
    fun s _ => curve_iff (move s),?_⟩
  · intro s
    have ch := Basis.quad Q e
    obtain ⟨j,opp,ne,all⟩ := candidates (move s) ch ((equator_iff (move s) ch).mpr t)
    exact ⟨j,opp,ne,fun _ a => all _ ((produced_iff p).mp a)⟩
  · intro s A a
    have ch := (produced_iff p).mp a
    exact ⟨(move s).recover ch,(equator_iff (move s) ch).mpr t,
      fun b => verified_iff.mpr ((prev.read s A ch).2.1 b)⟩
  · intro s K b
    have cal := calibration_iff (K:=K) (move s) b
    refine ⟨cal,fun c => ?_⟩
    have v := verified_iff.mpr (((prev.kernel b K (cal.mp c)).2.2 s).1)
    have ar := v.state.arithmetic
    exact ⟨v,ar.1,ar.2.1⟩

#print axioms generation_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
