import ThermalSpanReports

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- One positive attained observation realizes the exact partition
    and its finite code as well as the obstruction on the full shell.
    The next observation has an exact partition, too. -/
theorem thermal_span_reports_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (U' : X → Prop) (x m d n h c q t v : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    RetentionAfter Q e o K L (SameRow Q o) e U' ∧
    RadiusPeak Q e o U' x m ∧ ro_positive Q e o m ∧
    K x x d ∧ RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧ ro_less Q e o m n ∧
    SpanReach Q e o q e ∧ UnitPartition Q e o q (SpanGrid Q e o q) ∧
    ProjectionCensus Q e o m h c ∧ IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧
    IntrinsicSum Q q t e ∧ am_mul Q e o h t e ∧
    (∀ a b, PeakReport Q e o K L U' q t d a b ↔ ShellProjection Q e o m a ∧ SameRow Q a b) ∧
    ReportCode Q e o (fun a => ∃ z, am_mul Q e o t a z ∧ SpanGrid Q e o q z)
      (PeakReport Q e o K L U' q t d) h ∧
    (∀ j, rc_count Q e o j → ¬ ReportCode Q e o
      (ShellProjection Q e o m) (PeakReport Q e o K L U' q t d) j) ∧
    SpanReach Q e o v e ∧ UnitPartition Q e o v (SpanGrid Q e o v) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_span_reports (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,ce,pe,_,start,eval⟩ := part
  obtain ⟨U',x,m,run,peak,cm,pm⟩ := start e ce pe.2
  obtain ⟨d,n,h,c,q,t,kd,next,mn,em,hh,_,_,qt,_,ht,_,_,read,obstruction,test,fit⟩ := eval U' x m peak
  have reach := test.mpr cm
  obtain ⟨cover,census,_,code,_,_,v,_,_,_,_,_,_,_,again,partition⟩ := fit reach
  exact ⟨X,Q,e,o,K,L,U',x,m,d,n,h,c,q,t,v,ee,origin,solution,run,peak,pm,kd,next,mn,reach,
    cover,census,em,hh,qt,ht,read,code,obstruction pm.2,again,partition⟩

#print axioms thermal_span_reports_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
