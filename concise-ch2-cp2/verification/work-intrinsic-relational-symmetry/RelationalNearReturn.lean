import RelationalNearPivot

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


/-- Local matrices give genuine simultaneous changes on the full
    carrier. The untested transverse direction is recovered first. -/
theorem rn_pivot_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_pivot K e f) : lg_near K e := by
  intro x ex
  have vt := rn_local g ho cov ex (rn_pivot_tilt g ho cov test)
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have pin := on_vpin g (g.productive.mp pop) ho cov vt
  obtain ⟨a,b,p⟩ := test x ex
  obtain ⟨u,_,xu,_,_,au⟩ := (p x (.inl ex)).2 f (.inr rfl)
  have c := on_coupled pin (on_spread g ho cov vt ex (rn_lift g ho cov ex vt (rn_strip p)))
  exact ⟨u,_,c,xu,au rfl⟩

theorem rn_pivot_back (g : OrbitEquation K e f o) (ho : Origin L o)
    (axis : AxisOrbit K e o) (view : on_sight K e f) (near : lg_near K e) :
    rn_pivot K e f := by
  intro x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have pin := on_marks g (g.productive.mp pop) ho ex axis.1 view
  obtain ⟨h,D,c,xh,ah⟩ := near x ex
  obtain ⟨a,ae⟩ := c.2.1 e
  obtain ⟨b,bf⟩ := c.2.1 f
  have read {y u : X} (yu : D y u) : on_match K e f a b y u :=
    ⟨c.2.2 yu ae,c.2.2 yu bf⟩
  refine ⟨a,b,?_⟩
  intro y _
  obtain ⟨p,py⟩ := c.2.1 y
  refine ⟨⟨p,read py,?_⟩,?_⟩
  · intro ay w _ pw
    exact axis.regular (fun z => z x ex) ho ay (pin _ _ (on_equal _ (read py) pw))
  intro z _
  obtain ⟨u,yu⟩ := c.1 y
  obtain ⟨v,zv⟩ := c.1 z
  refine ⟨u,v,read yu,read zv,c.2.2 yu zv,?_⟩
  intro eq
  subst y
  have eq' := axis.regular (fun z => z x ex) ho ah (pin _ _ (on_equal _ (read xh) (read yu)))
  exact eq'.symm ▸ ah

theorem rn_pivot_of (r : ReturnsAt K e f o) : rn_pivot K e f :=
  rn_pivot_back r.2 r.spine.origin r.1.2.2.1 (on_sight_of r) (fun x _ => r.rawOrient x)

theorem rn_pivot_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ex : Links K e t) :
    lg_near K e ↔ Origin L o ∧ rn_pivot K e f := by
  constructor
  · intro near
    obtain ⟨ho,view,_⟩ := (on_iff g ax many ex).mp near
    exact ⟨ho,rn_pivot_back g ho (pp_orbit ax ho (fun z => z t ex)) view near⟩
  exact fun h => rn_pivot_near g h.1 (pp_cover ax) h.2

theorem rn_pivot_plain (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (ho : Origin L o) (ex : Links K e t) (test : rn_pivot K e f) :
    ob_plain K e f o := by
  have near := rn_pivot_near g ho (pp_cover ax) test
  have view := rn_watch g ho (pp_cover ax) ex (rn_pivot_tilt g ho (pp_cover ax) test)
  exact rn_plain g ax ho ex (rn_back g ho (pp_cover ax) view near)

#print axioms rn_pivot_near
#print axioms rn_pivot_back
#print axioms rn_pivot_of
#print axioms rn_pivot_iff
#print axioms rn_pivot_plain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
