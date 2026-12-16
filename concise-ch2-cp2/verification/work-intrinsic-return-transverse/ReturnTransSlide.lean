import ReturnTransMeet
import ReturnTransDetect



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

/-- A displaced point and its image have a common line. If that line
    crosses the occupied transverse row it would give a fixed point.
    Therefore every displacement is parallel to the reference axis. -/
theorem tr_slide (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (ef : sx_quiet L e f) (uv : M u v) (uf : L u f) (vf : L v f) : Slide L f M := by
  have nf : ¬ Origin L f := fun z => z u (links_swap uf)
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,s⟩ := tr_join_line ho ne ax rot p oe nf ef x y
  rcases test k with hit|quiet
  · obtain ⟨w,wf,r⟩ := tr_meet ho ne ax rot p oe nf ef test nk hit uf x
    obtain ⟨z,wz⟩ := p.total w
    have low := (p.compare nk xy wz).mp r
    have wk : Same L k w z := link (flip r) (link s low)
    have zf := (rb_shift_row (fun _ _ => links_swap) p
      (fun _ => ⟨u,v,uv,uf,vf⟩) wz).mp wf
    have high := rb_shift_meet (Q:=L) (fun _ _ => links_swap) wf zf
    obtain ⟨_,move,mw⟩ := rl_translate ho ne ax rot p oe w
    have same := detects_row (tr_detect ho ne ax rot ret self nf ef nk hit)
      (fun _ _ => links_swap) ho nf nk move mw high wk
    exact (tr_fixed ho ne ax rot ret self p oe nf ef wf wz same).elim
  have al := tr_local ho ne ax rot ret self nf ne (sc_reverse ho ax rot nf ef) quiet
  exact (cm_partner_same (sc_orbit ho ax rot nf nk al) x y).mp s

/-- The very same motion preserves the full pencil of every live
    transverse point, including the ones never used as witnesses. -/
theorem tr_every (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (ef : sx_quiet L e f) (uv : M u v) (uf : L u f) (vf : L v f)
    (nk : ¬ Origin L k) (ek : sx_quiet L e k) : Slide L k M := by
  have nf : ¬ Origin L f := fun z => z u (links_swap uf)
  have al := tr_local ho ne ax rot ret self nf ne (sc_reverse ho ax rot nf ef) ek
  have g := tr_slide ho ne ax rot ret self p oe test ef uv uf vf
  exact ⟨p,fun {x y} xy => (cm_partner_same (sc_orbit ho ax rot nf nk al) x y).mpr (g.along xy)⟩

#print axioms tr_slide
#print axioms tr_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
