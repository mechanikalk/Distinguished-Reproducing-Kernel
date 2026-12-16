import ReturnExcModels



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

variable {U V : X → X → Prop}

/-- Paired actions preserve intrinsic addition even when a point
    has multiple names. Only the separated presentation is used to
    prove the algebraic law, and the statement is on the original points. -/
theorem gr_dilate_add (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (xu : U x u) (yv : U y v) (zw : U z w) (sum : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w := by
  obtain ⟨_,Y,R,G,E,F,O,g,_,_,_,st,_⟩ := ir_iff.mp (ex_reconstruct h)
  have p := (sx_table st).spine
  have q := rb_shift_back (ir_pair g d)
  obtain ⟨i,xi⟩ := g.left x
  obtain ⟨j,yj⟩ := g.left y
  obtain ⟨k,zk⟩ := g.left z
  obtain ⟨l,ul⟩ := g.left u
  obtain ⟨m,vm⟩ := g.left v
  obtain ⟨n,wn⟩ := g.left w
  exact (ir_carry_sum g ul vm wn).mpr (p.parallel_pull (sc_parallel p q) (sc_fixed p (ir_pair g d))
    ⟨x,u,xi,ul,xu⟩ ⟨y,v,yj,vm,yv⟩ ⟨z,w,zk,wn,zw⟩ ((ir_carry_sum g xi yj zk).mp sum))

theorem gr_dilate_zero (h : ex_joint Q e o M) (d : sc_pair Q U V) : U o o := by
  obtain ⟨z,clas,_⟩ := ex_projections h
  obtain ⟨y,oy⟩ := d.1.1 o
  exact (clas _).1.mp ((sc_origin d oy).mp z) ▸ oy

/-- If the new mark is admissible, its opposite has a contact with
    the new mark. The two images of the old mark share this contact. -/
theorem gr_dilate_match (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (j : ex_joint Q a b N) : V e a := by
  obtain ⟨z,clas,_,ne,_,t,to',te⟩ := ex_projections h
  have bo := (clas b).1.mp (ex_projections j).1
  subst b
  obtain ⟨y,ty⟩ := d.1.1 t
  have sum := (ex_add h t o).mpr ⟨o,to',fun _ => Iff.rfl⟩
  obtain ⟨c,yc,row⟩ := (ex_add j y o).mp
    (gr_dilate_add h d ea ty (gr_dilate_zero h d) sum)
  have ya := (j.2.1.2.2.2 y c yc).resolve_right fun ⟨i,_,ci⟩ => z i ((row i).mp ci)
  obtain ⟨v,ev⟩ := d.2.1.1 e
  have hit := (d.2.2 ty ev).mp te
  have same := ge_touch (ge_same_direction (sc_swap h.1 d) d ev ea)
    (h.1 _ _ hit) (h.1 _ _ ya)
  have ra := ge_aligned (ex_live_e h.1 (ex_shift_of h.2.1)) ne h.2.2.1 (d.1.aligned ea)
  exact (ir_iff.mp (ex_reconstruct h)).1 ra same ▸ ev

/-- Equality at the original unit forces equality of the two actions
    on all rows, allowing a single action to carry the entire incidence table. -/
theorem gr_dilate_bridge (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (va : V e a) : Bridge Q Q U := by
  have live := ex_live_e h.1 (ex_shift_of h.2.1)
  have ne := (ex_projections h).2.2.2.1
  refine ⟨d.1.1,d.1.2.1,?_⟩
  intro x y i j xi yj
  obtain ⟨k,yk⟩ := d.2.1.1 y
  have row := ge_faithful h.1 live ne h.2.2.1 (sc_swap h.1 d) d va ea
    (fun _ => Iff.rfl) yk yj
  exact (d.2.2 xi yk).trans (mi_col h.1 row i)

#print axioms gr_dilate_add
#print axioms gr_dilate_zero
#print axioms gr_dilate_match
#print axioms gr_dilate_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
