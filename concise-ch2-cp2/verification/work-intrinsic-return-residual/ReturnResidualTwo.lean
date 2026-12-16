import ReturnResidualPlane
import ReturnResidualScalar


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

def rs_two (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ U V D z b t, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ D b t ∧ D t a

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

theorem rs_two_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (h : rs_two Q e o) : rs_two R E O := by
  intro y ry
  obtain ⟨a,ay,_,ra⟩ := d.flip.ray de ry
  rcases h a ra with eq|⟨U,V,D,z,b,t,u,g,ez,bz,bt,ta⟩
  · subst a
    exact .inl (sep _ _ (d.same_row ay dz))
  obtain ⟨Z,zz⟩ := d.left z
  obtain ⟨B,bb⟩ := d.left b
  obtain ⟨T,tt⟩ := d.left t
  exact .inr ⟨_,_,_,Z,B,T,ir_pair d u,ir_pair d g,⟨e,z,de,zz,ez⟩,
    ⟨b,z,bb,zz,bz⟩,⟨b,t,bb,tt,bt⟩,⟨t,a,tt,ay,ta⟩⟩

theorem rs_polar (p : Spine Q e f o) (anc : Anchor Q e) (h : rs_two Q e o) :
    ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a := by
  intro a ra na
  obtain ⟨_,_,_,_,b,_,u,g,ez,bz,bt,ta⟩ :=
    (h a ra).resolve_left (fun eq => na (eq.symm ▸ p.origin))
  obtain ⟨sq,d,c,un,dd,cb⟩ := rs_read p anc u g ez bz bt ta
  exact ⟨b,d,c,sq,un,dd,cb⟩

theorem rs_sample (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (h : rs_two Q e o) :
    ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T) := by
  intro M N m
  obtain ⟨a,ea⟩ := m.1.1 e
  have ra := ct_aligned (fun (eq : e=o) => ne (eq.symm ▸ zero)) loc (m.1.aligned ea)
  have ao : a≠o := fun eq => ne ((sc_origin m ea).mpr (eq.symm ▸ zero))
  obtain ⟨U,V,D,z,b,t,u,g,ez,bz,bt,ta⟩ := (h a ra).resolve_left ao
  exact ⟨e,a,U,V,_,z,b,ne,ea,u,⟨D,g,rfl⟩,ez,bz,t,bt,ta⟩

#print axioms rs_two
#print axioms rs_two_map
#print axioms rs_polar
#print axioms rs_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
