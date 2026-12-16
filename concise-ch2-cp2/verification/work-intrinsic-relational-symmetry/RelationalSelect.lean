import RelationalTransverse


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

/-- Transport the direct calculation to the new transverse name.
    This uses no saturation and no prior substitution principle. -/
theorem rl_reframe (g : Agree K (JointRead K e i o)) (s : Productive K e i o)
    (ne : ¬ Origin L e) (addr : ∀ x, Address K e x)
    (joint : rl_detect L e i)
    (w : Trial K e f o) (pi : Partner K f i) : Agree K (JointRead K e f o) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,stop,_⟩ := id s
  obtain ⟨M,m,oe⟩ := s.slides
  have same := cm_partner_same pi
  have sl : Slide (Links K) f M := ⟨m.toParallel,fun h => (same _ _).mp (m.along h)⟩
  have site := w.site ne (stop_thin (rl_rows g) stop) (fun x y h k => joint x y h ((same x y).mpr k)) sl oe addr
  have p := site.spine sl oe ne
  have ni := pi.live p.upright
  obtain ⟨a,d,gi⟩ := p.cover i
  have ao := p.silent gi.1 (link ((p.vertical i).mpr pi.aligned) (flip gi.2.2.1))
  subst a
  have nd : ¬ Origin (Links K) d := by
    intro hd
    have eq := p.pin hd
    subst d
    exact ni ((p.incidence.strip _ _ _ p.origin gi).symm ▸ p.origin)
  exact fun x y z => (g x y z).trans (cm_read p w gi ni nd x y z)

/-- Derive the transverse exchange for the selected mark. The
    input equation may use a different transverse representative. -/
theorem rl_get_trial (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) (et : L e t) (pt : Partner K e t) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Agree K (JointRead K e i o) ∧ rl_detect L e i := by
  have ne : ¬ Origin L e := fun z => z t et
  obtain ⟨i,D,pi,h⟩ := rl_setup g part ne ho ax joint rot
  have det : rl_detect L e i := fun x y a b => joint x y a ((cm_partner_same pi x y).mp b)
  obtain ⟨ei,ie,_⟩ := se_swap h
  have c := se_coupled h det et pt
  have s := rl_productive g part
  have orient := rl_orient g part rot
  have row := s.constant_any ho orient (fun x y z => (g x y z).mpr)
  have w : Trial K e i o :=
    ⟨row,ho,ax,orient,_,rl_motion g part c,ei,ie,fun _ _ _ _ _ => c.stable⟩
  have read := rl_reframe g s ne (fun x => rl_address g (part x)) joint w (pair_back pi)
  exact ⟨i,pi,w,read,det⟩

theorem rl_select (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) (et : L e t) (pt : Partner K e t) :
    ∃ i, Partner K f i ∧ pp_input K e i o := by
  obtain ⟨i,pi,w,read,det⟩ := rl_get_trial g part ho ax joint rot et pt
  exact ⟨i,pi,rl_close read part rep det w (fun z => z t et)⟩

#print axioms rl_reframe
#print axioms rl_get_trial
#print axioms rl_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
