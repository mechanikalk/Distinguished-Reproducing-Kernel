import ReturnBasisRows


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

theorem rb_square_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ x y, SameRow R x y → x=y) (h : rb_square Q e o) : rb_square R E O := by
  intro A B ra rb
  obtain ⟨a,da,_,ra'⟩ := d.flip.ray de ra
  obtain ⟨b,db,_,rb'⟩ := d.flip.ray de rb
  rcases h a b ra' rb' with eq|eq|⟨H,J,U,V,t,v,z,m,n,eb,az,et,ta,bv,vz⟩
  · subst a
    exact .inl (sep _ _ (d.same_row da dz))
  · subst b
    exact .inr (.inl (sep _ _ (d.same_row db dz)))
  obtain ⟨_,dt⟩ := d.left t
  obtain ⟨_,dv⟩ := d.left v
  obtain ⟨_,dy⟩ := d.left z
  exact .inr (.inr ⟨_,_,_,_,_,_,_,ir_pair d m,ir_pair d n,
    ⟨_,_,de,db,eb⟩,⟨_,_,da,dy,az⟩,⟨_,_,de,dt,et⟩,⟨_,_,dt,da,ta⟩,
    ⟨_,_,db,dv,bv⟩,⟨_,_,dv,dy,vz⟩⟩)

theorem rb_slide_map (d : Bridge Q R G) (df : G f F) (sl : Slide Q f M) :
    Slide R F (ir_push G M) := by
  refine ⟨ir_parallel d sl.toParallel,?_⟩
  rintro _ _ ⟨_,_,dx,dy,xy⟩
  exact d.same df dx dy (sl.along xy)

theorem rb_reach_map (d : Bridge Q R G) (de : G e E) (df : G f F)
    (reach : sx_reach Q e f) : sx_reach R E F := by
  intro A
  obtain ⟨x,dx⟩ := d.right A
  rcases reach x with ⟨t,rt,q⟩|al
  · obtain ⟨_,dt,_,rt'⟩ := d.ray de rt
    exact .inl ⟨_,rt',(d.edge dx dt).mp q⟩
  exact .inr ((ir_aligned d df dx).mp al)

theorem rb_row_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (sep : ∀ x y, SameRow Q x y → x=y)
    (h : rb_square Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  have r := (s.radial _ _).mpr ra
  rcases h a a r r with eq|eq|⟨_,_,_,_,_,_,_,_,n,ea,_⟩
  · exact .inl eq
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s n,ea⟩,fun b row =>
    sep _ _ (fun t => (s _ _).trans (((row t).symm).trans (s _ _).symm))⟩

#print axioms rb_square_map
#print axioms rb_slide_map
#print axioms rb_reach_map
#print axioms rb_row_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
