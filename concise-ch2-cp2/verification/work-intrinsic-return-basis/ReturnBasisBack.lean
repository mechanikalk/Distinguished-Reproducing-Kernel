import ReturnBasisSquare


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

/-- The earlier simultaneous solution supplies one successful frame
    and a two-step walk for each requested pair. -/
theorem rb_local_of (g : ir_base Q e o) (c : sc_cycle Q e o) : rb_local Q e o := by
  have rep := (ir_shorten g c).2
  have sym := g.1
  have zero := g.2.1
  have ne := sc_live sym g.2.2.1
  have s := sx_graph sym zero ne
  have ax := sc_axis sym s zero ne rep
  intro a b ra rb
  rcases rep a ra with eq|⟨M,N,m,read⟩
  · exact .inl eq
  rcases sc_target rep rb with eq|⟨⟨F,G,j,p,ej,jb⟩,_⟩
  · exact .inr (.inl eq)
  have u := sc_double p
  have eb : Chain F F e b := ⟨_,ej,jb⟩
  obtain ⟨t,et⟩ := m.1.1 e
  obtain ⟨a',ta⟩ := m.1.1 t
  have same : a=a' := (read _ _ (sc_refl Q) _).mpr ⟨e,t,a',rfl,et,ta,fun _ => Iff.rfl⟩
  subst a'
  obtain ⟨v,bv⟩ := m.1.1 b
  obtain ⟨z,vz⟩ := m.1.1 v
  have az := (read _ _ u _).mpr ⟨b,v,z,eb,bv,vz,fun _ => Iff.rfl⟩
  refine .inr (.inr ⟨M,N,_,_,sx_next Q (sx_quiet Q e),z,m,u,eb,az,?_,
    (ir_angular g c a).mpr ⟨_,ra,fun _ => Iff.rfl⟩,?_⟩)
  · intro P first step
    exact step _ _ _ _ _ (first _ _ et bv) ta vz
  intro x hit
  have ex := (aligned_change s e x).mp ((ir_angular g c x).mp hit)
  rcases ax.1 _ ex with eq|px
  · subst x
    exact zero_axis zero
  have pa : Partner (sx_edges Q e o) e a := ⟨_,_,sc_link sym s (sc_double m),t,et,ta⟩
  exact (s.radial _ _).mpr (ax.2 _ _ pa px)

#print axioms rb_local_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
