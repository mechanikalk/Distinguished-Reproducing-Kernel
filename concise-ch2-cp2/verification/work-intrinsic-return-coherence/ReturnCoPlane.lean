import ReturnCoChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Separate rows before reconstructing arithmetic. Only the one
transverse symmetry has been proved to preserve the probe tables. -/
theorem co_plane (g : co_process Q e o M) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E I O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Spine R E I O ∧ Anchor R E := by
  have sym := g.1
  have zero := co_origin g
  have ne := ex_live_e sym g.2.1
  have loc := co_initial g
  have ax := co_axes (co_stage_of g)
  have s := sx_graph sym zero ne
  have ret := loc.1
  have turn := g.2.2.2.2.1.1
  have step := gr_turn_step sym zero (co_step g) turn ax ret
  have test := tr_resolve sym zero (co_step g)
  obtain ⟨f,U,nf,ef,r,fe⟩ := co_one g
  have reach := sc_reach sym zero ne step ret s ax (gr_orient s turn) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨Y,R,G,d,sep⟩ := gr_rows sym zero ne ax turn nf sl ao oe ae reach
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨F,df⟩ := d.left f
  obtain ⟨O,dz⟩ := d.left o
  obtain ⟨A,da⟩ := d.left a
  have sy := ir_push_sym d sym
  have zo := (d.origin dz).mp zero
  have live : ¬ Origin R E := fun silent => ne ((d.origin de).mpr silent)
  have eq := sx_graph sy zo live
  have axis := rs_orbit sy zo live (rs_orbit_map d de dz sep loc)
  have rot : Orient (sx_edges R E O) E := by
    apply gr_orient eq
    intro b
    obtain ⟨x,xb⟩ := d.right b
    obtain ⟨y,T,m,xy,h⟩ := turn x
    obtain ⟨c,yc⟩ := d.left y
    have br : Bridge R R (ir_push G T) := by
      refine ⟨ir_total d m.left,ir_onto d m.right,?_⟩
      rintro _ _ _ _ ⟨a,u,xa,uc,r⟩ ⟨b,v,yb,vd,s⟩
      exact (d.edge xa yb).symm.trans ((m.edge r s).trans (d.edge uc vd))
    exact ⟨c,_,br,⟨x,y,xb,yc,xy⟩,(ir_aligned d de yc).mp h⟩
  have thin : Thin R := fun row no => no (sep _ _ row)
  have x0 : ir_push G M A O := ⟨_,_,da,dz,ao⟩
  have x1 : ir_push G M O E := ⟨_,_,dz,de,oe⟩
  obtain ⟨I,p,anc⟩ := gr_spine sy zo thin eq axis rot
    (rb_slide_map d df sl) x1 x0 ((d.edge da de).mp ae) (rb_reach_map d de df reach)
    ⟨E,_,ir_turn d sym r,⟨_,_,df,de,fe⟩,⟨E,.inl rfl,fun _ => Iff.rfl⟩⟩
  exact ⟨Y,R,G,E,I,O,d,sep,co_distinct (co_stage_of g),de,dz,p,anc⟩

#print axioms co_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
