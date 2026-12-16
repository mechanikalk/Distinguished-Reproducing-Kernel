import NativeCompleteInput

/-! An exhaustive projection return is equivalent to the complete compact labels. For the converse any admissible orbit pair works. -/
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

theorem orbit_seed (d : Datum K e f o) : LabelOrbit K e e ∧ LabelOrbit K e f := by
  obtain ⟨u,v,_⟩ := normal_axes d.spine d.anchor
  exact ⟨(label_orbit d e).mpr u,(label_orbit d f).mpr v⟩

theorem NearTest.uniform (g : NearTest Q K e f o) (d : Datum K e f o)
    (k : K e e t) : Exhaustion Q e f o t := by
  have p := g.spine
  have val := (g.edges.dual e true e e t).mpr (((dual_tests_datum.mp d).2 _ _ _).mp k)
  obtain ⟨h,add,_,sq,cu⟩ := (column_value p (.inl rfl) t).mp val
  have mul := p.incidence.projective_times p.moves
  exact (exhaustion_iff p g.anchor g.abelian t).mpr ((transferStop_iff p g.anchor g.abelian
    ((p.incidence.projective_plus p.moves _ _ _).mp add)
    ((mul _ _ _).mp sq) ((mul _ _ _).mp cu)).mpr rfl)

theorem NearTest.return_of_datum (g : NearTest Q K e f o) (d : Datum K e f o) :
    OrbitReturn Q K e f o := by
  obtain ⟨_,_,t,r⟩ := g.2.2.2
  have k := (r.diagonal g t).mpr rfl
  have stop := (exhaustion_iff g.spine g.anchor g.abelian _).mp (g.uniform d k)
  obtain ⟨u,v,w⟩ := normal_axes g.spine g.anchor
  obtain ⟨_,l,m⟩ := (chosen_pair g.spine g.anchor g.abelian u v w t).mpr stop
  obtain ⟨ee,ef⟩ := orbit_seed d
  exact ⟨_,_,_,ee,k,(full_walk_iff g.spine
    (fun _ h => normal_live g.spine (g.on_orbit h))).mpr ⟨_,_,_,ee,ef,w,l,m⟩,g.unit_row⟩

theorem return_iff (g : NearTest Q K e f o) :
    OrbitReturn Q K e f o ↔ Datum K e f o := ⟨g.datum,g.return_of_datum⟩

theorem complete_test_iff : CompleteTest K e f o ↔ Datum K e f o := by
  refine ⟨fun ⟨_,g,r⟩ => g.near.datum r,fun d => ?_⟩
  have g := datum_input d
  exact ⟨_,g,g.near.return_of_datum d⟩

theorem exact_recovery :
    SurveyInput (KernelEdges K) K e f o ∧ OrbitReturn (KernelEdges K) K e f o ↔
    CompleteTest K e f o := by
  refine ⟨fun h => ⟨_,h⟩,fun h => ?_⟩
  have d := complete_test_iff.mp h
  exact ⟨datum_input d,(datum_input d).near.return_of_datum d⟩

theorem complete_marks (g : CompleteTest K e f o) (h : CompleteTest K a b v) :
    o=v ∧ e=a := joint_marks (joint_datum.mpr (complete_test_iff.mp g))
      (joint_datum.mpr (complete_test_iff.mp h))

#print axioms orbit_seed
#print axioms NearTest.uniform
#print axioms NearTest.return_of_datum
#print axioms return_iff
#print axioms complete_test_iff
#print axioms exact_recovery
#print axioms complete_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
