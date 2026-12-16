import ReturnGrowTurnFrame

/-! Full return from plain incidence bridges and one crossed transverse turn, allowing several names for a single row. -/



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


theorem gr_solve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (h : rb_local Q e o) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f)
    (one : ∃ b U, sc_turn Q U ∧ U f b ∧ Aligned Q e b) : ir_base Q e o ∧ sc_cycle Q e o := by
  have ax := rb_orbit sym zero ne h
  have s := sx_graph sym zero ne
  have ret := rb_return zero ne h
  have reach := sc_reach sym zero ne step ret s ax (gr_orient s turn) test nf ef
  have shorter := rb_shorten sym zero ne step h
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
  have sq := rb_square_map d de dz sep shorter
  have axis := rb_row_orbit sy zo live sep sq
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
  obtain ⟨b,U,r,fb,ab⟩ := one
  obtain ⟨B,db⟩ := d.left b
  have thin : Thin R := fun row no => no (sep _ _ row)
  have x0 : ir_push G M A O := ⟨_,_,da,dz,ao⟩
  have x1 : ir_push G M O E := ⟨_,_,dz,de,oe⟩
  obtain ⟨I,p,anc⟩ := gr_spine sy zo thin eq axis rot
    (rb_slide_map d df sl) x1 x0 ((d.edge da de).mp ae) (rb_reach_map d de df reach)
    ⟨B,_,ir_turn d sym r,⟨_,_,df,db,fb⟩,(ir_aligned d de db).mp ab⟩
  exact ir_iff.mpr ⟨rb_axis sym zero ne h,Y,R,G,E,I,O,d,sep,de,dz,rb_complete p anc sq⟩

theorem gr_turn_slides (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e)
    (nk : ¬ Origin Q k) (ek : sx_quiet Q e k) : Slide Q k M := by
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  have rot := gr_orient s turn
  have f := tr_move s step
  have sy : ∀ x y, Links (sx_edges Q e o) x y → Links (sx_edges Q e o) y x :=
    fun _ _ => links_swap
  have z := (s.origin o).mp zero
  obtain ⟨u,v,w,q,vw,vu,wu⟩ := f.2.2.1
  have d := tr_every z (tr_live sy z f) ax rot (tr_layers s r)
    (tr_self sy z f) f.1 f.2.1 (tr_resolve sy z f) q vw vu wu
    (fun a => nk ((s.origin _).mpr a)) ((sc_transfer s).mp ek)
  exact bn_move_slide s.reverse d

theorem gr_turn_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : sx_step Q e o := by
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  exact ⟨M,a,step.1,ao,step.2.1,ae,fun _ q n _ _ xy =>
    (gr_turn_slides sym zero step turn ax r n q).along xy⟩

/-- The surviving crossed turn needs to align only one occupied
    transverse direction. Every other point can use a plain bridge. -/
theorem gr_joint (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (loc : ge_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (one : ∃ f y D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f y ∧
      Aligned Q e y ∧ ge_cross Q e D D) : ex_joint Q e o M := by
  have h := ex_angular_of sym step loc
  have zero := ex_origin sym (ex_shift_of step) h.1 (fun _ r => ct_partner h r) turn
  have ne := tr_live sym zero step
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  have walk := ge_local sym ne neq loc
  have shift := gr_turn_step sym zero step turn (gr_axes sym zero ne h) h.1
  obtain ⟨f,y,D,nf,ef,d,fy,ey,c⟩ := one
  have full := gr_solve sym zero ne shift turn (tr_resolve sym zero step) walk nf ef
    ⟨y,D,ge_turn sym ne neq loc d c,fy,ey⟩
  exact ⟨sym,step,loc,(ge_marked.mpr full).2.2.2.2⟩

theorem gr_one_of (h : ex_joint Q e o M) :
    ∃ f y D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f y ∧
      Aligned Q e y ∧ ge_cross Q e D D := by
  obtain ⟨f,u,_,q,_,uf,_⟩ := h.2.1.2.2.1
  obtain ⟨y,D,d,fy,a,c⟩ := h.2.2.2 f
  exact ⟨f,y,D,fun z => z u (h.1 _ _ uf),q,d,fy,a,c⟩

#print axioms gr_solve
#print axioms gr_turn_slides
#print axioms gr_turn_step
#print axioms gr_joint
#print axioms gr_one_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
