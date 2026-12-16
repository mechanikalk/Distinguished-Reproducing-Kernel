import ReturnExtBinary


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {A B : Y → Y → Prop} {U V : X → X → Prop}

/-- One live test per motion pushes through any correspondence
    of incidence tables, even when points have multiple names. -/
theorem ex_lift_sample (d : Bridge Q R G)
    (h : ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)) :
    ex_sample R (fun D => ∃ T, sc_pair R T T ∧ D = Chain T T) := by
  intro A B m
  obtain ⟨x,y,U,V,_,z,b,nx,⟨u,v,xu,yv,uv⟩,g,⟨T,t,rfl⟩,xz,bz,k,bk,ky⟩ :=
    h _ _ (ir_pair d.flip m)
  obtain ⟨Z,hz⟩ := d.left z
  obtain ⟨P,hb⟩ := d.left b
  obtain ⟨J,hk⟩ := d.left k
  exact ⟨u,v,_,_,_,Z,P,fun ho => nx ((d.origin xu).mpr ho),uv,
    ir_pair d g,⟨_,ir_pair d t,rfl⟩,
    ⟨x,z,xu,hz,xz⟩,⟨b,z,hb,hz,bz⟩,J,⟨b,k,hb,hk,bk⟩,⟨k,y,hk,yv,ky⟩⟩

theorem ex_lift_branch (d : Bridge Q R G)
    (h : ∀ x y, ir_push (fun u x => G x u) A x y →
      ∃ z b, U x z ∧ V b z ∧ Chain D D b y) :
    ∀ u v, A u v → ∃ z b, ir_push G U u z ∧ ir_push G V b z ∧
      Chain (ir_push G D) (ir_push G D) b v := by
  intro u v uv
  obtain ⟨x,xu⟩ := d.right u
  obtain ⟨y,yv⟩ := d.right v
  obtain ⟨z,b,xz,bz,k,bk,ky⟩ := h x y ⟨u,v,xu,yv,uv⟩
  obtain ⟨Z,hz⟩ := d.left z
  obtain ⟨P,hb⟩ := d.left b
  obtain ⟨J,hk⟩ := d.left k
  exact ⟨Z,P,⟨x,z,xu,hz,xz⟩,⟨b,z,hb,hz,bz⟩,J,⟨b,k,hb,hk,bk⟩,⟨k,y,hk,yv,ky⟩⟩

theorem ex_lift_whole (d : Bridge Q R G)
    (h : ex_whole Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)) :
    ex_whole R (fun D => ∃ T, sc_pair R T T ∧ D = Chain T T) := by
  intro A B m
  obtain ⟨U,V,_,g,⟨T,t,rfl⟩,p,q⟩ := h _ _ (ir_pair d.flip m)
  exact ⟨_,_,_,ir_pair d g,⟨_,ir_pair d t,rfl⟩,ex_lift_branch d p,ex_lift_branch d q⟩

#print axioms ex_lift_sample
#print axioms ex_lift_branch
#print axioms ex_lift_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
