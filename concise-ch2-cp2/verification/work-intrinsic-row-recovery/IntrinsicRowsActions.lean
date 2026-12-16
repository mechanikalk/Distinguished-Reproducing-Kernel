import IntrinsicRowsRead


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
variable {E F O A B C J L P U V W : Y}

variable {L' : Y → Y → Y → Prop}

theorem ir_transport_map (d : Bridge Q R G) (k : ir_carry G K L') (t : Transport K D) :
    Transport L' (ir_push G D) := by
  refine ⟨ir_total d t.1,ir_onto d t.2.1,?_⟩
  rintro a b u v ⟨x,i,dx,di,s⟩ ⟨y,j,dy,dj,h⟩ w
  obtain ⟨z,dz⟩ := d.right w
  exact (k dx dy dz).symm.trans ((t.2.2 s h z).trans (k di dj dz))

/-- Recover both kinds of symmetry on the original names. -/
theorem ir_actions (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    (∀ D, sc_turn Q D ↔ Transport A D) ∧
      ∀ M N, sc_pair Q M N ↔ LinkedPair A M N := by
  have eq := (ir_read g c).1
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp ⟨g,c⟩
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have k : ir_carry G (Dual Q e true) (Dual R E true) := ir_carry_dual p s d de true
  obtain ⟨turn,pair⟩ := sc_symmetries st
  constructor
  · intro D
    constructor
    · intro h
      have t := (turn _).mp (ir_turn d g.1 h)
      refine ⟨h.1,h.2.1,?_⟩
      intro x y u v m n z
      obtain ⟨a,dx⟩ := d.left x
      obtain ⟨b,dy⟩ := d.left y
      obtain ⟨i,du⟩ := d.left u
      obtain ⟨j,dv⟩ := d.left v
      obtain ⟨w,dz⟩ := d.left z
      exact (k dx dy dz).trans ((t.2.2 ⟨x,u,dx,du,m⟩ ⟨y,v,dy,dv,n⟩ w).trans
        (k du dv dz).symm)
    intro t
    have h := (turn _).mpr (ir_transport_map d k t)
    refine ⟨t.1,t.2.1,?_⟩
    intro x y u v m n M N joint
    obtain ⟨a,dx⟩ := d.left x
    obtain ⟨b,dy⟩ := d.left y
    obtain ⟨i,du⟩ := d.left u
    obtain ⟨j,dv⟩ := d.left v
    exact (ir_hit d g.1 joint dx dy).trans ((h.2.2 ⟨x,u,dx,du,m⟩ ⟨y,v,dy,dv,n⟩ _ _
      (ir_pair d joint)).trans (ir_hit d g.1 joint du dv).symm)
  intro M N
  refine ⟨fun h => ⟨sc_line eq h.1,sc_line eq h.2.1,?_⟩,sc_pair_of eq⟩
  intro x y u v m n z
  obtain ⟨a,dx⟩ := d.left x
  obtain ⟨b,dy⟩ := d.left y
  obtain ⟨i,du⟩ := d.left u
  obtain ⟨j,dv⟩ := d.left v
  obtain ⟨w,dz⟩ := d.left z
  have t := (pair _ _).mp (ir_pair d h)
  have r := t.2.2 ⟨x,u,dx,du,m⟩ ⟨y,v,dy,dv,n⟩ w
  exact ⟨(k dx dy dz).trans (r.1.trans (k du dv dz).symm),
    (k dy dx dz).trans (r.2.trans (k dv du dz).symm)⟩

#print axioms ir_transport_map
#print axioms ir_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
