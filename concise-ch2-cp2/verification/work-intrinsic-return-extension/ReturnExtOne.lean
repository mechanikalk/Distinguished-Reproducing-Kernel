import ReturnExtIndependent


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

theorem ex_one_sample (d : Bridge Q R G)
    (h : ex_sample Q (fun D => sc_pair Q D D)) :
    ex_sample R (fun D => sc_pair R D D) := by
  intro A B m
  obtain ⟨x,y,U,V,D,z,b,nx,⟨u,v,xu,yv,uv⟩,g,t,xz,bz,by'⟩ :=
    h _ _ (ir_pair d.flip m)
  obtain ⟨Z,hz⟩ := d.left z
  obtain ⟨P,hb⟩ := d.left b
  exact ⟨u,v,_,_,_,Z,P,fun ho => nx ((d.origin xu).mpr ho),uv,
    ir_pair d g,ir_pair d t,⟨x,z,xu,hz,xz⟩,⟨b,z,hb,hz,bz⟩,⟨b,y,hb,yv,by'⟩⟩

theorem ex_one_across (d : Bridge Q R G) (h : ex_once Q) : ex_once R := by
  intro A B m u v uv
  obtain ⟨x,xu⟩ := d.right u
  obtain ⟨y,yv⟩ := d.right v
  obtain ⟨U,V,D,z,b,g,t,xz,bz,by'⟩ := h _ _ (ir_pair d.flip m) x y ⟨u,v,xu,yv,uv⟩
  obtain ⟨Z,hz⟩ := d.left z
  obtain ⟨P,hb⟩ := d.left b
  exact ⟨_,_,_,Z,P,ir_pair d g,ir_pair d t,
    ⟨x,z,xu,hz,xz⟩,⟨b,z,hb,hz,bz⟩,⟨b,y,hb,yv,by'⟩⟩

/-- The thermal response on the separated chart already follows
    from separate returns on the input relation. -/
theorem ex_independent_chart (g : ir_base Q e o) (h : ex_independent Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let L := Dual R E true
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ G e E ∧ G o O ∧
      DistinctAxis Q e ∧ ReturnsAt L E F O ∧
      (∀ x, ∃ w, Temperature.Response L E F x 3 2 w) ∧
      (ex_sync Q e o ↔ ∃ u, mi_quarter (sx_dual st).1.spine u) := by
  obtain ⟨s,S,W,run,read⟩ := h
  obtain ⟨Y,R,G,E,F,O,d,sep,pin,de,do',st⟩ := ex_names g s (ex_initial g.1 run read)
  have ne := sc_live g.1 g.2.2.1
  have sample : ex_sample Q (fun D => sc_pair Q D D) := by
    intro M N m
    obtain ⟨a,ea⟩ := m.1.1 e
    obtain ⟨U,V,D,z,b,t,k,ez,bz,ba⟩ := ex_axis g.2.1 ne read m ea
    exact ⟨e,a,U,V,_,z,b,ne,ea,t,sc_pair_run run k,ez,bz,ba⟩
  let r := (sx_dual st).1
  have eq := (sx_dual st).2.1
  have br := ex_equiv eq
  have full := (ex_global_one r).mp (ex_one_sample br (ex_one_sample d sample))
  have heat := ex_heat r (ex_local full)
  refine ⟨Y,R,G,E,F,O,st,d,sep,de,do',pin,r,heat,?_⟩
  constructor
  · rintro ⟨T,P,w,hit,ret,c⟩
    have rep := (ex_chart st).mp (ex_lift_sample d (ex_force g w hit ret c))
    have sign := (rl_history r).mp ((bn_move_round eq _ _).mp rep)
    exact ((ex_difference r).mp ((ex_synchronized r).mpr
      ((script_sign_history_iff r).mp sign))).2
  intro q
  have sign := (ex_synchronized r).mp
    ((ex_difference r).mpr ⟨(ex_independent_iff r).mpr heat,q⟩)
  have rep := (bn_move_round eq _ _).mpr
    ((rl_history r).mpr ((script_sign_history_iff r).mpr sign))
  exact (ex_sync_iff g).mpr (ir_iff.mpr ⟨pin,Y,R,G,E,F,O,d,sep,de,do',st,rep⟩).2

#print axioms ex_one_sample
#print axioms ex_one_across
#print axioms ex_independent_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
