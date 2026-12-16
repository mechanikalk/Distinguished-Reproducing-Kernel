import BinaryReturnNearLift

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
variable {U V : X → X → Prop}

theorem bn_second (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : br_base K e f o)
    (et : Links K e t) (pt : Partner K e t)
    (test : lg_near K e) (yf : Links K y f) : lr_reaches K e f := by
  obtain ⟨_,m,oe⟩ := g.2.2
  obtain ⟨z,yz⟩ := m.total y
  have zf := (m.along yz f (.inl rfl)).mp yf
  rcases lr_address ho cov et pt test (g.1 y) with r|yo
  · exact lr_onward ho cov test r (links_swap yf)
  rcases lr_address ho cov et pt test (g.1 z) with r|zo
  · exact lr_onward ho cov test r (links_swap zf)
  have ez := (m.compare (fun q => q t et) oe yz).mp (fun u ru => (yo u ru).symm)
  have hi : Same (Links K) e e o := fun u ru => (ez u ru).trans (zo u ru)
  exact (ho t ((total_on_line hi pt.aligned).mp et)).elim

/-- The vertical test already produces a transverse contact.
    The motion for f then covers the whole vertical axis, including
    the origin. All remaining rows have a horizontal contact. -/
theorem bn_orient (g : br_base K e f o) (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) (ex : Links K e x) : RawOrient K e := by
  have view := bn_watch g det ho cov ex (bn_pivot_tilt g ho cov test)
  have vt := bn_vertical g det ho cov ex view
  have near := bn_near g det ho cov test vt
  obtain ⟨_,_,fy⟩ := (view f).resolve_left (bn_live ho g ex)
  obtain ⟨_,pt,et⟩ := bn_probe g ho cov ex
  obtain ⟨u,D,c,fu,pu⟩ := lr_push ho cov
    (bn_second ho cov g et pt near (links_swap fy)) fy
  intro a
  rcases lr_address ho cov et pt near (g.1 a) with r|zero
  · exact r
  obtain ⟨b,ab⟩ := c.1 a
  refine ⟨b,D,c,ab,?_⟩
  rcases vt a (flip zero) with eq|pa
  · subst a
    exact ⟨_,zero_axis ((c.bridge.origin ab).mp ho),fun _ => Iff.rfl⟩
  obtain ⟨_,_,m,eu⟩ := pu
  exact total_on_axis m eu (four_aligned c.bridge fu ab pa.aligned)

#print axioms bn_second
#print axioms bn_orient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

