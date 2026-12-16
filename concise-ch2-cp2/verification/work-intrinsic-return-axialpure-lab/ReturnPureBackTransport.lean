import ReturnPureBackAxis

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

/-- Aliases away from the marked axis do not affect the datum. -/
theorem pure_back_transport (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (dist : DistinctAxis R E) (fr : sgl_frame Q e o M)
    (ok : Concise.ContactInput.datum Q) : Concise.ContactInput.datum R := by
  have axis := pure_back_axis d de dz dist fr
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  have sym := ir_push_sym d fr.1
  have sum := ir_parallel d base.2.1.1
  obtain ⟨_,_,oe,_,f,D,q,b,fe,row,step⟩ := fr
  obtain ⟨F,df⟩ := d.left f
  have quiet := ir_quiet d de df q
  have nf : ¬ Origin R F := fun z =>
    ex_live_e base.1 base.2.1 ((b.origin fe).mp ((d.origin df).mpr z))
  have up : ∀ A B, pmv_pair R A B → sc_pair R A B :=
    fun _ _ => pmv_reflect sym (sgl_reach axis) (ge_off sym nf quiet)
  apply sgl_literal.mpr
  refine ⟨E,O,_,⟨sym,pmx_of sum,⟨o,e,dz,de,oe⟩,axis,F,_,quiet,across_bridge d b,⟨f,e,df,fe,de⟩,
    ?_,pure_back_step d de df up step dist⟩,?_⟩
  · rintro a u v ⟨x,y,dx,xy,dy⟩ ⟨z,w,dz',zw,dw⟩
    obtain ⟨_,ne,ax,_⟩ := ent_facts base
    have pin := ((ax e (.inl rfl)).resolve_left ne).2
    have eq := pin x (d.flip.same_row de dx)
    subst x
    exact ent_push_same d de dz' dy dw up (row z y w xy zw)
  intro H h a u v eu av
  obtain ⟨x,dx⟩ := d.right a
  obtain ⟨y,dy⟩ := d.right u
  obtain ⟨z,dz'⟩ := d.right v
  have pair := ir_pair d.flip (up _ _ h)
  have ok' := sgl_iff.mp (sgl_literal.mp ok)
  exact ent_push_same d de dx dy dz' up (ent_all ok' (pmv_of pair)
    ⟨E,u,de,dy,eu⟩ ⟨a,v,dx,dz',av⟩)

#print axioms pure_back_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
