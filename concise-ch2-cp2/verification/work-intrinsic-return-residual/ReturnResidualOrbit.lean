import ReturnResidualPath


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

theorem rs_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ct_axis Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases h.2 _ ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,p,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s p,ea⟩,fun x row =>
    pin x (fun t => (s _ _).trans ((row t).trans (s _ _).symm))⟩

theorem rs_names (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ct_axis Q e o) : DistinctAxis Q e := by
  intro x y rx row
  rcases h.2 x rx with eq|⟨_,pin⟩
  · subst x
    have oy : Origin Q y := fun t yq => zero _ ((row t).mp yq)
    rcases ct_partner h (zero_axis oy) with eq|⟨_,_,m,ey⟩
    · exact eq
    exact (ne ((sc_origin m ey).mpr oy)).elim
  exact pin y (fun t => (row t).symm)

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

theorem rs_orbit_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (h : ct_axis Q e o) :
    ct_axis R E O := by
  refine ⟨ex_return_map d de h.1,?_⟩
  intro a ra
  obtain ⟨x,dx,_,rx⟩ := d.flip.ray de ra
  rcases ct_partner h rx with eq|⟨M,N,m,ex⟩
  · subst x
    exact .inl (sep _ _ (d.same_row dx dz))
  exact .inr ⟨⟨_,_,ir_pair d m,e,x,de,dx,ex⟩,fun b row => (sep a b row).symm⟩

#print axioms rs_orbit
#print axioms rs_names
#print axioms rs_orbit_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
