import ObservedNearReturn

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- Only the points with vanishing first reading need be tested
    for membership in the second orbit. -/
def on_vertical (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, Same (Links K) e o x → x=o ∨ Partner K f x

theorem on_vertical_of (r : ReturnsAt K e f o) : on_vertical K e f o :=
  fun x z => r.1.move r.active r.spine.upright ((r.spine.vertical x).mp z)

theorem on_zero (ho : Origin L o) (cov : AxisCover K e o)
    (s : Productive K e f o) (a : Aligned L f x) : Same L e o x := by
  intro t rt
  refine ⟨fun h => (ho _ h).elim,?_⟩
  intro xt
  exfalso
  exact lr_cross_all ho s a ((cov t ⟨_,rt,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho x (eq ▸ links_swap xt))) xt

theorem on_vpin (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (vt : on_vertical K e f o) :
    on_pin K e f := by
  have axis {k : X} (c : AxisCover K k o) {u v : X} (test : on_read K u k v k) :
      Same L k u v := by
    intro z rz
    rcases c z ⟨z,rz,fun _ => Iff.rfl⟩ with eq|p
    · subst z
      exact ⟨fun hit => (ho _ (links_swap hit)).elim,fun hit => (ho _ (links_swap hit)).elim⟩
    exact on_same test p
  exact fun _ _ h => g.joint (axis cov h.1)
    (axis (fun z az => vt z (on_zero ho cov s az)) h.2)

theorem on_probe (g : OrbitEquation K e f o) (ho : Origin L o) (cov : AxisCover K e o)
    (ex : Links K e x) : ∃ t, Partner K e t ∧ Links K e t := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨t,p⟩ := contact_addresses path ex x
  have et := links_swap ((lr_read ho cov p e (.inl rfl)).mp (links_swap ex))
  exact ⟨t,(cov t ⟨_,p.1,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho e (eq ▸ links_swap et)),et⟩

/-- The only representatives required are the neighbors of e
    and one extra point, f. -/
theorem on_reduce (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (vt : on_vertical K e f o) (ex : Links K e t) (x : X) :
    x=o ∨ ∃ M N y, LinkedPair K M N ∧ M y x ∧ (Links K e y ∨ y=f) := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨_,pa,ea⟩ := on_probe g ho cov ex
  rcases lr_touch ho cov ea pa (contact_addresses path ex x) with ⟨_,⟨_,_,m,eu⟩,xu⟩|xo
  · obtain ⟨y,yx⟩ := m.2.1.2.1 x
    exact .inr ⟨_,_,y,m.swap,yx,.inl ((m.link eu yx).mpr (links_swap xu))⟩
  rcases vt x (flip xo) with eq|⟨_,_,m,fx⟩
  · exact .inl eq
  exact .inr ⟨_,_,f,m,fx,.inr rfl⟩

#print axioms on_vertical
#print axioms on_vertical_of
#print axioms on_zero
#print axioms on_vpin
#print axioms on_probe
#print axioms on_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
