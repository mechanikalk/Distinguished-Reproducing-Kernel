import RHRefold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {R : X → X → Prop} {K L U V : X → X → X → Prop}
variable {Z T W : Prop} {B : OnFrame}

open OrbitPlane.Polar

/-- The auxiliary factor has its own contact relation. Transport Start
    to that relation before recovering the factor there. -/
theorem chart_factor (st : Start Q e f o) :
    Start (Touches (Projective.form Q e true) o) e f o ∧
    FactorDatum (Projective.form Q e true) e f o := by
  have eq : Agree (Projective.form Q e true) (Projective.form Q e true) := fun _ _ _ => Iff.rfl
  have edge := factor_contact st eq
  have hit := start_equiv st edge
  exact ⟨hit,factor_of_form hit (edge.form e true)⟩

/-- Compare the original source with the independently recomputed
    source at an arbitrary later compact table. The unit and origin
    are unique even against another choice of source marks. -/
def ChartComparison (K U : X → X → X → Prop) (e : X)
    {Y : Type} (R : Y → Y → Prop) (a b c : Y) (F : Y → X) : Prop :=
  Presented U e R a b c F ∧ Start R a b c ∧
  Start (Touches (Projective.form R a true) c) a b c ∧
  FactorDatum (Projective.form R a true) a b c ∧
  OrbitSource (Table K F) a b c ∧ OrbitSource (Table U F) a b c ∧
  Agree (Table U F) (HeightTable (Table K F)) ∧
  Agree (HeightTable (Table K F)) (HeightTable (Table U F)) ∧
  ∀ x y z, OrbitSource (Table U F) x y z → z=c ∧ x=a

theorem chart_compare {Y : Type} {R : Y → Y → Prop} {a b c : Y} {F : Y → X}
    (chart : Presented K e R a b c F) (same : Agree U K) :
    ChartComparison K U e R a b c F := by
  have later := presented_again chart same
  obtain ⟨_,_,_,_,_,st,_,_,_,_,_,_,_,_,_,_,first,_⟩ := frame_chart X K e Y R a b c F chart
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ret,second,_⟩ := frame_chart X U e Y R a b c F later
  obtain ⟨_,_,_,_,within,full⟩ := joint_height_iff.mpr ret
  obtain ⟨hit,factor⟩ := chart_factor st
  have ag : Agree (Table K F) (Table U F) := fun x y z => (same (F x) (F y) (F z)).symm
  have eq := au_links ag
  exact ⟨later,st,hit,factor,first,second,first.height_unique second eq within full,
    first.incidence_same second eq,fun _ _ _ h => second.marks h⟩

/-- The same presentation, marks and map work at every endpoint.
    No second source is supplied as a premise. -/
theorem chart_records {Y : Type} {R : Y → Y → Prop} {a b c : Y} {F : Y → X}
    (live : hs_ongoing Q e K L) (chart : Presented K e R a b c F) :
    hs_member K L (ChartComparison K K e R a b c F) ∧
    ∀ W U V T, hs_course K L W U V T → hs_member U V (ChartComparison K U e R a b c F) := by
  have all : ∀ W U V T, hs_course K L W U V T →
      hs_member U V (ChartComparison K U e R a b c F) := by
    intro W U V T path
    obtain ⟨same,_,_,_,_,_,write,_⟩ := live W U V T path
    exact (write _).mp (chart_compare chart same)
  exact ⟨all True K L True hs_course_start,all⟩

#print axioms chart_factor
#print axioms chart_compare
#print axioms chart_records
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
