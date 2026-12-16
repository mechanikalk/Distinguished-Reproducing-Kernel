import ReturnTransShorten
import ReturnTransLines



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

/-- Two directions are enough to detect silence whenever one is
    transverse and the other has a contact on the reference axis. -/
theorem tr_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (nk : ¬ Origin L k)
    (hit : ∃ t, Radial L e t ∧ L k t) : Detects L f k := by
  intro z off w zw
  have nz : ¬ Origin L z := fun h => h w zw
  have fz : sx_quiet L f z := fun t r => off t (.inl r)
  have kz : sx_quiet L k z := fun t r => off t (.inr r)
  have fk := tr_local ho ne ax rot ret self nf nz fz (sc_reverse ho ax rot nz kz)
  have relation := sc_orbit ho ax rot nf nk fk
  have fe := sc_reverse ho ax rot nf ef
  have low : Same L f o e := fun t r =>
    ⟨fun h => (ho t h).elim,fun h => (fe t r h).elim⟩
  have ke : sx_quiet L k e := fun t r et =>
    ho t (((cm_partner_same relation o e).mpr low t r).mpr et)
  obtain ⟨t,rt,kt⟩ := hit
  exact sc_reverse ho ax rot ne ke t rt kt

/-- If one point were fixed up to rows, its perpendicular would be
    perpendicular to the displaced origin as well. -/
theorem tr_fixed (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e) (nf : ¬ Origin L f)
    (ef : sx_quiet L e f) (wf : L w f) (wz : M w z) (same : SameRow L w z) :
    False := by
  obtain ⟨k,nk,kw⟩ := tr_perp ho ne ax rot nf ef w
  have low : Same L k o w := fun t r =>
    ⟨fun h => (ho t h).elim,fun h => (kw t r h).elim⟩
  have high := (p.compare nk oe wz).mp low
  have ke : sx_quiet L k e :=
    fun t r et => kw t r ((same t).mpr ((high t r).mp et))
  have ew := tr_local ho ne ax rot ret self ne nk (sc_reverse ho ax rot ne ke) kw
  obtain ⟨t,r,row⟩ := ew
  exact ef t r (links_swap ((row f).mpr wf))

#print axioms tr_detect
#print axioms tr_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
