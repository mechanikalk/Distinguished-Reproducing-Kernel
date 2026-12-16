import ReturnGrowFoot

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

/-- One displaced point whose line meets the reference axis gives
    an actual stationary point. Only the axis needs unique names. -/
theorem gr_fixed (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (nk : ¬ Origin L k)
    (hit : ∃ t, Radial L e t ∧ L k t) (xy : M x y) (s : Same L k x y) :
    ∃ w, Radial L e w ∧ M w w := by
  obtain ⟨w,fw,r⟩ := gr_foot ho ne ax rot nf ef test nk hit x
  obtain ⟨z,wz⟩ := p.total w
  have low := (p.compare nk xy wz).mp r
  have wk : Same L k w z := link (flip r) (link s low)
  have fe := sc_reverse ho ax rot nf ef
  have base : Same L f o e :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (fe t rt h).elim⟩
  have high : Same L f w z := link (flip fw) (link base ((p.compare nf oe wz).mp fw))
  obtain ⟨_,move,mw⟩ := rl_translate ho ne ax rot p oe w
  have same := detects_row (tr_detect ho ne ax rot ret self nf ef nk hit)
    (fun _ _ => links_swap) ho nf nk move mw high wk
  have al := tr_shorten ho ne ax rot ret self nf ef
    (z:=w) (fun t rt h => ho t ((fw t rt).mpr h))
  have fixed : M w w := ax.regular ne ho al same ▸ wz
  obtain ⟨t,rt,row⟩ := al
  exact ⟨w,(ax.regular ne ho ⟨t,rt,fun _ => Iff.rfl⟩ row).symm ▸ rt,fixed⟩

/-- Construct either a point where the motion stops or preservation
    of the chosen transverse comparison for this step. -/
theorem gr_split (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (xy : M x y) :
    (∃ w, Radial L e w ∧ M w w) ∨ Same L f x y := by
  obtain ⟨k,nk,s⟩ := tr_join_line ho ne ax rot p oe nf ef x y
  rcases test k with hit|quiet
  · exact .inl (gr_fixed ho ne ax rot ret self p oe test nf ef nk hit xy s)
  have al := tr_local ho ne ax rot ret self nf ne (sc_reverse ho ax rot nf ef) quiet
  exact .inr ((cm_partner_same (sc_orbit ho ax rot nf nk al) x y).mp s)

#print axioms gr_fixed
#print axioms gr_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
