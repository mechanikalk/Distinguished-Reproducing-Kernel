import NativeRoleTest

/-! Iterate the raw scan once. The return test is evaluated just at the endpoint of the clock panel. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def Observe (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  Evolve Q e f o (TableReturnTo Q K e f o)

def Observed (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  Expansion Q K e f o (TableReturnTo Q K e f o)

theorem observe_renew (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (k : PreservesProbes Q K) : Agree (Observe Q K e f o) (Renew Q e f o) := by
  have entry (x y z : X) := (shift_entry p x y z).trans (row_factor p a x y z).symm
  have test (t : X) := table_return_iff (t:=t) p a eq k
  intro x y z
  constructor
  · rintro ⟨h,t,b,tick,stop,base,run⟩
    exact ⟨h,t,(entry _ _ _).mp tick,(test t).mp stop,b,(entry _ _ _).mp base,run⟩
  rintro ⟨h,t,tick,stop,b,base,run⟩
  exact ⟨h,t,b,(entry _ _ _).mpr tick,(test t).mpr stop,(entry _ _ _).mpr base,run⟩

theorem Observed.renew (g : Observed Q K e f o) : Agree K (Renew Q e f o) :=
  fun x y z => (g.2.2.2 x y z).trans
    (observe_renew g.spine g.contact g.edges g.probes x y z)

theorem Observed.datum (g : Observed Q K e f o) (hit : Recognized K Q) :
    Datum K e f o := by
  have tests := g.tests_iff.mp hit
  have out := survey_change (renew_output tests).1 (fun x y z => (g.renew x y z).symm)
  exact out.near.datum ((renew_fixed out).mp g.renew)

theorem incidence_of_tests (d : DualTests Q e f o) : IncidenceSite Q e f o := by
  have p := d.1.geometry.spine
  exact ⟨p.origin,fun _ _ => p.reverse,two_sections p,p.exchange,p.orbits⟩

theorem SurveyInput.observe (g : SurveyInput Q K e f o) :
    Agree (Observe Q K e f o) (Renew Q e f o) :=
  observe_renew g.near.spine g.near.anchor g.near.edges g.near.2.2.1

#print axioms Observe
#print axioms Observed
#print axioms observe_renew
#print axioms Observed.renew
#print axioms Observed.datum
#print axioms incidence_of_tests
#print axioms SurveyInput.observe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
