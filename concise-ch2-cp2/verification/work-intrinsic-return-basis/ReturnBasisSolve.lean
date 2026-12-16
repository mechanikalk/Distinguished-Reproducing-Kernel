import ReturnBasisTransfer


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

/-- Commutativity and the square roots supplied by different local
    diagrams suffice to reconstruct the full chart and its repeat law. -/
theorem rb_complete (p : Spine Q e f o) (unit : Anchor Q e) (sq : rb_square Q e o) :
    Start Q e f o ∧ rl_round Q e o := by
  have st : Start Q e f o := start_iff.mpr ((commute_presents p).mpr
    ⟨unit,(commute_abelian p).mpr (rb_commute p sq)⟩)
  refine ⟨st,?_⟩
  obtain ⟨r,s,_⟩ := sx_dual st
  apply (bn_move_round s _ _).mpr
  apply (rl_history r).mpr
  apply (script_sign_history_iff r).mpr
  apply (script_sign_squares_iff r).mpr
  intro x rx
  obtain ⟨a,t⟩ := rb_roots p sq ((s.radial _ _).mpr rx)
  exact ⟨a,(r.spine.incidence.projective_times r.spine.moves _ _ _).mp
    ((s.times _ _ _ _).mp ((p.incidence.projective_times p.moves _ _ _).mpr t))⟩

theorem rb_solve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (h : rb_local Q e o) : ir_base Q e o ∧ sc_cycle Q e o := by
  have ax := rb_orbit sym zero ne h
  have s := sx_graph sym zero ne
  have ret := rb_return zero ne h
  obtain ⟨f,nf,ef⟩ := sx_live ne ret
  have reach := sc_reach sym zero ne step ret s ax (sc_orient s (sc_position s turn)) test nf ef
  have shorter := rb_shorten sym zero ne step h
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨Y,R,G,d,sep⟩ := rb_rows sym zero ne ax turn nf sl ao oe ae reach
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
  have rot := sc_position eq (ir_orientation d sym de turn)
  have thin : Thin R := fun row no => no (sep _ _ row)
  have x0 : ir_push G M A O := ⟨_,_,da,dz,ao⟩
  have x1 : ir_push G M O E := ⟨_,_,dz,de,oe⟩
  obtain ⟨I,p,anc⟩ := sc_spine sy zo thin eq axis rot
    (rb_slide_map d df sl) x1 x0 ((d.edge da de).mp ae) (rb_reach_map d de df reach)
  exact ir_iff.mpr ⟨rb_axis sym zero ne h,Y,R,G,E,I,O,d,sep,de,dz,rb_complete p anc sq⟩

#print axioms rb_complete
#print axioms rb_solve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
