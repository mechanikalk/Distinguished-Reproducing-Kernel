import NativeAreaReturn

/-! Carry the geometric proofs and their hypotheses in the numbered solution. -/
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

open Generation Continuity AreaLaw
open Projective (metric)
open NativeIncidenceDiagram (Stretch)

structure AreaReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : ContinuityReport Q e f i
  comparison : ∀ b x y q t, GramAreas Q e f b x y q t ↔ metric Q e b x y q t
  chord : ¬ Q e e → ∀ x y w v, Secant Q e f x y w v ↔ ¬ Q x y ∧ Stretch Q e f x y w v
  ratio : ¬ Q e e → ∀ b, Agree (AreaLaw.SignedRatio Q e f b) (Dual Q e b)
  observations : ¬ Q e e → ∀ K b, Survey Q e f K b ↔ Agree K (Dual Q e b)
  inverse : ∀ x y, AreaInverse Q e f x y ↔ Projective.inverse Q e x y
  powers : ∀ x y z, AreaPower Q e f x y z ↔ Projective.exponent Q e x y z
  readings : Sweep Q e → Builds Q e f (AreaQuadrance Q e f true) ∧ Builds Q e f (AreaSpread Q e f true)
  construction : Sweep Q e → ∀ b, RealizedTable (AreaLaw.SignedRatio Q e f b) ∧
    ∀ A, Flow.Channel Q e A → RealizedTable (FromMetric A b)
  replay : Sweep Q e → ∀ K b, Survey Q e f K b → AreaReplay Q e b K ∧ RealizedTable K ∧
    ¬ State (Transposed K)

theorem area_report (h : Three Q e f i) : AreaReport Q e f i := by
  have prev := continuity_report h
  have p := prev.prior.prior.prior.initial.basic.panel
  have move (s : Sweep Q e) := prev.prior.prior.mobile.mpr (prev.prior.prior.sweep.mp s)
  have ret (s : Sweep Q e) {K} {b} (a : Agree K (Dual Q e b)) : RealizedTable K :=
    realized_table.mpr (reproducing_iff.mpr (((prev.prior.table s K b).2
      ((calibration_iff (move s) b).mpr a)).1))
  refine ⟨prev,gram_iff p,secant_iff p,AreaLaw.signed_ratio p,fun c _ => survey_iff p c,
    fun x y => (area_inverse_iff p x y).trans (p.inverse_iff x y).symm,area_power_iff p,?_,?_,?_⟩
  · intro s
    obtain ⟨q,t,_⟩ := bootstrap_areas (prev.prior.plane.mp s)
    exact ⟨q,t⟩
  · intro s b
    exact ⟨ret s (AreaLaw.signed_ratio p ((move s).bootstrap.clean e) b),
      fun _ a => ret s (from_metric (move s) a b)⟩
  · intro s K b test
    have k := ret s ((survey_iff p ((move s).bootstrap.clean e) b).mp test)
    exact ⟨survey_replay (move s) test,k,(symmetry_limit k).2.2.2.2.2⟩

#print axioms AreaReport
#print axioms area_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
