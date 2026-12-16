import ReturnMeetProbe
import ReturnMeetOrigin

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

/-- A single transverse trial is sufficient to rule out loops. The
additional tests against simultaneous actions are not used here. -/
theorem mt_clean (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ∀ x, Radial Q e x → ¬ M x x) (turns : co_turns Q e o) :
    ∀ x, ¬ Q x x := by
  have st := mt_stage sym step (free e (.inl rfl)) turns
  have zero := st.2.1
  have ne := ex_live_e sym step
  have loc := mt_initial sym step (free e (.inl rfl)) turns
  have ax := co_axes st
  have s := sx_graph sym zero ne
  have ret := loc.1
  have turn := turns.1
  have move := gr_step sym step loc turn free
  have step := gr_turn_step sym zero move turn ax ret
  have test := tr_resolve sym zero move
  obtain ⟨f,U,ef,br,fe,trial⟩ := turns.2
  have nf : ¬ Origin Q f := fun h => ne ((br.origin fe).mp h)
  have r := mt_probes st br trial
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
  intro x xx
  obtain ⟨v,xv⟩ := d.left x
  exact Polar.clean p anc v ((d.edge xv xv).mp xx)

#print axioms mt_clean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
