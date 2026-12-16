import RelationalNearMatrix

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


/-- Only neighbors of the first mark are inspected. Horizontal ones
    require nothing further. At the others one transverse contact
    and matching on the small matrix suffice. -/
def rn_test (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → Aligned (Links K) e x ∨
    (∃ t, Partner K f t ∧ Links K x t) ∧
    ∃ a b, Aligned (Links K) a x ∧ rn_matrix K e f a b

theorem rn_split (test : rn_test K e f) : rn_tilt K e f :=
  fun _ ex => (test _ ex).imp id And.left

theorem rn_near (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (test : rn_test K e f) : lg_near K e := by
  intro x ex
  rcases test x ex with ax|⟨_,a,b,ax,q⟩
  · have c : Coupled K Eq := by
      refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
      rintro _ _ _ _ rfl rfl _ _ _
      exact Iff.rfl
    exact ⟨x,Eq,c,rfl,ax⟩
  have view := rn_watch g ho cov ex (rn_split test)
  have vt := rn_vertical g ho cov ex view
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  exact on_reaches (on_marks g (g.productive.mp pop) ho ex cov view)
    (on_spread g ho cov vt ex (rn_lift g ho cov ex vt q)) ax

theorem rn_back (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (view : on_sight K e f) (near : lg_near K e) :
    rn_test K e f := by
  intro x ex
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  rcases on_split g (g.productive.mp pop) ho cov view ex with ax|hit
  · exact .inl ax
  obtain ⟨y,D,c,xy,ay⟩ := near x ex
  obtain ⟨a,ae⟩ := c.2.1 e
  obtain ⟨b,bf⟩ := c.2.1 f
  exact .inr ⟨hit,a,b,four_aligned c.bridge.flip ae xy ay,rn_copy c ae bf⟩

theorem rn_of (r : ReturnsAt K e f o) : rn_test K e f :=
  rn_back r.2 r.spine.origin (pp_cover (pp_axis_of r)) (on_sight_of r) (fun x _ => r.rawOrient x)

theorem rn_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ex : Links K e t) :
    lg_near K e ↔ Origin L o ∧ rn_test K e f := by
  constructor
  · intro near
    obtain ⟨ho,view,_⟩ := (on_iff g ax many ex).mp near
    exact ⟨ho,rn_back g ho (pp_cover ax) view near⟩
  exact fun h => rn_near g h.1 (pp_cover ax) h.2

theorem rn_plain (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (ho : Origin L o) (ex : Links K e t) (test : rn_test K e f) :
    ob_plain K e f o := by
  have cov := pp_cover ax
  have near := rn_near g ho cov test
  have vt := rn_local g ho cov ex (rn_split test)
  refine ⟨g,ax,vt,?_⟩
  intro x hx
  obtain ⟨y,D,c,xy,ay⟩ := near x hx
  obtain ⟨a,ae⟩ := c.2.1 e
  obtain ⟨b,bf⟩ := c.2.1 f
  exact ⟨a,b,four_aligned c.bridge.flip ae xy ay,rn_lift g ho cov ex vt (rn_copy c ae bf)⟩

#print axioms rn_test
#print axioms rn_split
#print axioms rn_near
#print axioms rn_back
#print axioms rn_of
#print axioms rn_iff
#print axioms rn_plain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
