import ReturnPureLift
import ReturnEntryPush

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {C : Y → Y → Y → Prop} {A : Y → Y → Y → Y → Prop}

variable {S T : Y → Y → Prop} {B C' : Y}

theorem pure_back_axis (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (dist : DistinctAxis R E) (fr : sgl_frame Q e o M) : sgl_axis R E O := by
  have upgrade := (cpx_pairs (ent_marked.mp (sgl_exact.mp fr)).1).1
  intro b rb
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de rb
  rcases fr.2.2.2.1 a ra with eq|⟨H,J,x,y,m,⟨i,ei,ix⟩,xy,pin⟩
  · subst a
    exact .inl (dist rb (d.same_row dz da)).symm
  obtain ⟨X',dx⟩ := d.left x
  obtain ⟨Y',dy⟩ := d.left y
  obtain ⟨I',di⟩ := d.left i
  refine .inr ⟨_,_,X',Y',pmv_of (ir_pair d (upgrade H J m)),
    ⟨I',⟨e,i,de,di,ei⟩,(d.edge di dx).mp ix⟩,⟨x,y,dx,dy,xy⟩,?_⟩
  intro w l h
  obtain ⟨z,dz'⟩ := d.right w
  obtain rfl := pin z ((ir_aligned d de dz').mpr l) ((d.edge dz' dy).mpr h)
  exact dist rb (d.same_row dz' da)

theorem pure_back_step (d : Bridge Q R G) (de : G e E) (df : G f F)
    (up : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (step : sgl_step Q e f M) (dist : DistinctAxis R E) :
    sgl_step R E F (ir_push G M) := by
  rintro a b ⟨x,u,dx,du,xu⟩
  rcases step x u xu with ⟨t,rt,ut⟩|⟨xe,⟨rx,h⟩|⟨t,k,V,rt,ut,v,xk,rk⟩⟩
  · obtain ⟨T',dt,_,r⟩ := d.ray de rt
    exact .inl ⟨T',r,(d.edge du dt).mp ut⟩
  · exact .inr ⟨(d.edge dx de).mp xe,.inl ⟨ir_carry_push_radial dist d de dx rx,
      ent_push_same d de de dx dx up h⟩⟩
  obtain ⟨T',dt,_,r⟩ := d.ray df rt
  obtain ⟨K',dk,_,s⟩ := d.ray de rk
  exact .inr ⟨(d.edge dx de).mp xe,.inr ⟨T',K',_,r,(d.edge du dt).mp ut,
    across_bridge d v,⟨_,_,dx,xk,dk⟩,s⟩⟩

#print axioms pure_back_axis
#print axioms pure_back_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
