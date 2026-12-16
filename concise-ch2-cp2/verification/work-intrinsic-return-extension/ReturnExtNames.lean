import ReturnExtFirst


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

/-- Read both coordinates directly from the first motion data.
    The construction follows ir_names up to the independent axis test. -/
theorem ex_coordinates (g : ir_base Q e o) (r : sx_return Q e)
    (read : sc_read Q e o (fun M => M)) :
    ∃ D, sc_turn Q D ∧ (∀ x, ∃ p, ir_coord Q D e x p) ∧
      ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q) := by
  obtain ⟨sym,zero,sh,turn,test⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne (sc_first Q e) read
  have rot := sc_position s turn
  have step := sc_step sym zero sh rot ax
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  have reach := sc_reach sym zero ne step r s ax (sc_orient s rot) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have live : ¬ Origin (Links A) e := fun z => ne ((s.origin _).mpr z)
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho live ax h oe ao ((s _ _).mp ae) cover
  have proj := sx_project ho ax h oe pt et cover
  have base : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,ru,hx⟩ := proj x
    exact sx_address ru hx
  have sep := sx_distinguish base ho live ax rot (sx_detect ho live ax pt et rot cover)
  obtain ⟨b,D,d,fb,ab⟩ := turn f
  have br := (sc_coupled s d).bridge
  have nb := fun z => nf ((s.origin _).mpr ((br.origin fb).mpr z))
  have pb := sc_at ho ax nb ((aligned_change s _ _).mp ab)
  obtain ⟨total,eq⟩ := ir_coordinates ho ax pt et fb br pb sep proj
  refine ⟨D,d,fun x => (total x).imp (fun p => (ir_move_coord s x p).mpr),?_⟩
  intro x y p q xp yq
  have move : SameRow Q x y ↔ SameRow (Links A) x y :=
    ⟨fun t z => (s _ _).symm.trans ((t z).trans (s _ _)),
     fun t z => (s _ _).trans ((t z).trans (s _ _).symm)⟩
  exact move.trans (eq _ _ _ _ ((ir_move_coord s x p).mp xp) ((ir_move_coord s y q).mp yq))

/-- A separated starting chart from independent direction return and a
    first reading. Only the original marked axis must have exact names,
    and that follows from the reading itself. -/
theorem ex_names (g : ir_base Q e o) (r : sx_return Q e) (h : sc_read Q e o (fun M => M)) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Start R E F O := by
  obtain ⟨D,_,cov,eq⟩ := ex_coordinates g r h
  have d := ir_bridge g.1 cov eq
  have sep := ir_unique g.1 cov eq
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨O,do'⟩ := d.left o
  have pin : DistinctAxis Q e := ex_distinct g h
  have axis : DistinctAxis (ir_graph Q D e) E := fun _ row => sep _ _ row
  have base := ir_relax.mpr ⟨fun k bad => bad (sep _ _ k),ir_base_map d de do' g⟩
  obtain ⟨F,st⟩ := ex_base.mp ⟨base,ex_return_map d de r,ex_read_map pin axis d de do' h⟩
  exact ⟨ir_space Q D e,_,_,E,F,O,d,sep,pin,de,do',st⟩

#print axioms ex_coordinates
#print axioms ex_names
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
