import ReturnKeepLoop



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

local notation "L" => Links K

/-- If a live point on the axis is quiet there, transport every
    contact of the reference to that point to obtain a contradiction. -/
theorem tr_away (ho : Origin L o) (ax : AxisOrbit K e o)
    (self : ¬ sx_quiet L e e) (nf : ¬ Origin L f) (ef : sx_quiet L e f) :
    ¬ Aligned L e f := by
  intro al
  obtain ⟨_,_,m,move⟩ := sc_at ho ax nf al
  apply self
  intro t rt et
  obtain ⟨u,tu⟩ := m.2.1.1 t
  obtain ⟨v,rv,row⟩ := (m.2.1.2.2 tu e).mp ⟨t,rt,fun _ => Iff.rfl⟩
  exact ef v rv (links_swap ((row f).mpr (links_swap ((m.link move tu).mp et))))

/-- Reciprocity and the contact at the reference force any returning
    layer to include the endpoints of all two-step quiet paths. -/
theorem tr_shorten (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (fz : sx_quiet L f z) :
    Aligned L e z := by
  have back := sc_reverse ho ax rot nf ef
  obtain ⟨S,k,_,all⟩ := ret
  have run := k (fun U => U f ∨ ∀ y, sx_quiet L f y → U y) (.inl ef) (by
    rintro U (u|u)
    · exact .inr fun y fy => ⟨f,nf,u,fy⟩
    exact .inl ⟨e,ne,u e back,ef⟩)
  exact all z ((run.resolve_left (fun h => tr_away ho ax self nf ef (all f h))) z fz)

/-- Move the starting point to the reference axis and pull the
    shortened path back. No parallel shift is needed. -/
theorem tr_local (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nx : ¬ Origin L x) (ny : ¬ Origin L y)
    (xy : sx_quiet L x y) (yz : sx_quiet L y z) : Aligned L x z := by
  obtain ⟨a,⟨D,d,xa⟩,ea⟩ := rot x
  have g := Transport.links d
  obtain ⟨b,yb⟩ := g.left y
  obtain ⟨c,zc⟩ := g.left z
  have na := fun zero => nx ((g.origin xa).mpr zero)
  have nb := fun zero => ny ((g.origin yb).mpr zero)
  obtain ⟨_,_,p,m⟩ := sc_at ho ax na ea
  have al (u : X) : Aligned L e u → Aligned L a u :=
    fun h => total_on_axis (linked_reverse p) m h
  have ab := sn_move_quiet g xa yb xy
  have eb : sx_quiet L e b := by
    intro t rt hit
    obtain ⟨u,ru,row⟩ := al t ⟨t,rt,fun _ => Iff.rfl⟩
    exact ab u ru (links_swap ((row b).mpr (links_swap hit)))
  exact four_aligned g.flip xa zc
    (al c (tr_shorten ho ne ax rot ret self nb eb (sn_move_quiet g yb zc yz)))

#print axioms tr_away
#print axioms tr_shorten
#print axioms tr_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
