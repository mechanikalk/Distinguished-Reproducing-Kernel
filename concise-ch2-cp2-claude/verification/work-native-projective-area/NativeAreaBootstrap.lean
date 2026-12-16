import NativeAreaSurvey
import NativeAreaMetric
import NativeAreaPower

/-! Start with marked incidence alone. Each of the two independently computed readings then supplies the operation graphs and both signed tables. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

structure Builds (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) : Prop where
  reading : FromReading Q e A
  arithmetic : AreaArithmetic Q e f A
  actual : ∀ x y q t, Flow.Rebuild A x y q t ↔ GramAreas Q e f true x y q t
  replay : ∀ b, AreaReplay Q e b (FromMetric A b)
  returns : ∀ b, Survey Q e f (FromMetric A b) b

omit p in
theorem builds (m : Mobile Q e f i) (a : Flow.Channel Q e A) : Builds Q e f A := by
  have r := m.recover a
  exact ⟨r,area_arithmetic m.panel r.decoded.arithmetic,
    fun x y q t => (r.decoded.decodes.read x y q t).trans (gram_iff m.panel true x y q t).symm,
    from_metric_replay m a,fun b => (survey_iff m.panel (m.bootstrap.clean e) b).mpr
      (from_metric m a b)⟩

omit p in
theorem bootstrap_areas (d : Planar Q e f) :
    Builds Q e f (AreaQuadrance Q e f true) ∧ Builds Q e f (AreaSpread Q e f true) ∧
    (∀ x y, ∃ q t, GramAreas Q e f true x y q t ∧
      ∀ a b, GramAreas Q e f true x y a b → a=q ∧ b=t) ∧
    (∀ x y, Radial Q e x → Mark Q e y → AxisValue Q e (AreaPower Q e f x y)) ∧
    (∀ b, Survey Q e f (SignedRatio Q e f b) b ∧ AreaReplay Q e b (SignedRatio Q e f b)) := by
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp d)
  have p := m.panel
  have c := m.bootstrap
  refine ⟨builds m (.inl (gram_quadrance p true)),builds m (.inr (gram_spread p true)),?_,
    (area_power_unique_iff p).mpr (p.clear_iff.mp (fun x _ _ _ => c.clean x)),fun b =>
      ⟨(survey_iff p (c.clean e) b).mpr (signed_ratio p (c.clean e) b),signed_ratio_replay m b⟩⟩
  intro x y
  obtain ⟨_,_,g⟩ := c.full x y
  exact ⟨_,_,(gram_iff p true _ _ _ _).mpr g.1,fun a b u => g.2 a b ((gram_iff p true _ _ _ _).mp u)⟩

#print axioms Builds

#print axioms builds
#print axioms bootstrap_areas
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
