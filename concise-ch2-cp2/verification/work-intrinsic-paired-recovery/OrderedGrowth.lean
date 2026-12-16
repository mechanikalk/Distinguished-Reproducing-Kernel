import OrderedSites

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {D M N : X → X → Prop}

/-- A finite observed part of one central orbit can be enlarged by a
    fresh intermediate row. Repeating the same motion twice must give
    one of the old endpoints. All comparison labels are retained. -/
def ordered_grows (K : X → X → X → Prop) (x : X) :=
  ∀ S : X → Prop, Batch S → (∃ y, S y) →
    (∀ y, S y → ∃ D, CentralMotion K D ∧ D x y) →
    ∃ M z y, CentralMotion K M ∧ M x z ∧ M z y ∧ S y ∧
      ∀ w, S w → ¬ SameRow (Links K) z w

/-- A singleton batch already forces a common square root on the
    whole state, even when the observer is off the two marked axes. -/
theorem ordered_grows_steps (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (grow : ordered_grows K x) :
    ∀ D, CentralMotion K D → ∃ M, CentralMotion K M ∧
      ∀ t y, D t y → ∃ z, M t z ∧ M z y := by
  have p := r.spine
  apply (ordered_central_steps r).mpr
  intro c unit
  have g := ordered_central_scale r unit
  obtain ⟨y,xy⟩ := g.1.1 x
  obtain ⟨M,z,w,m,xz,zw,eq,_⟩ := grow _ (Release.single y) ⟨y,rfl⟩
    (fun v hv => ⟨_,g,show ProjectiveScale (Links K) e c x v from hv.symm ▸ xy⟩)
  change w=y at eq
  subst w
  obtain ⟨b,eb⟩ := m.1.1 e
  obtain ⟨ub,sc⟩ := ordered_central_read r m eb
  obtain ⟨d,bb⟩ := p.product ub.radial ub.radial
  have same := (ordered_scale_square p bb).mpr ⟨z,sc _ _ xz,sc _ _ zw⟩
  exact ⟨_,ub,ordered_scale_unique p nx same xy (fun _ => Iff.rfl) ▸ bb⟩

theorem ordered_grows_iff (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    ordered_grows K x ↔
      ∀ D, CentralMotion K D → ∃ M, CentralMotion K M ∧
        ∀ t y, D t y → ∃ z, M t z ∧ M z y := by
  refine ⟨ordered_grows_steps r nx,?_⟩
  intro steps S batch inh reach
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have axis (y) (sy : S y) : ∃ a, UnitFactor (Links K) e f a ∧ ProjectiveScale (Links K) e a x y := by
    obtain ⟨D,g,xy⟩ := reach y sy
    obtain ⟨a,ea⟩ := g.1.1 e
    obtain ⟨ua,sc⟩ := ordered_central_read r g ea
    exact ⟨_,ua,sc _ _ xy⟩
  obtain ⟨U,fu,unit,read⟩ := ordered_sites p nx batch axis
  obtain ⟨t,st⟩ := inh
  obtain ⟨a,_,ta⟩ := axis t st
  obtain ⟨c,b,hc,⟨hb,bb⟩,no⟩ := ReversalAxis.fresh_scalar p anc ab
    ((ordered_central_steps r).mp steps) fu ⟨a,(read a).mpr ⟨t,st,ta⟩⟩ unit
  obtain ⟨y,sy,cy⟩ := (read c).mp hc
  obtain ⟨z,xz,zy⟩ := (ordered_scale_square p bb).mp cy
  refine ⟨_,z,y,ordered_central_scale r hb,xz,zy,sy,?_⟩
  intro w sw same
  obtain ⟨a,_,aw⟩ := axis w sw
  obtain rfl := ordered_scale_unique p nx xz aw same
  exact no ((read _).mpr ⟨w,sw,aw⟩)

#print axioms ordered_grows
#print axioms ordered_grows_steps
#print axioms ordered_grows_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
