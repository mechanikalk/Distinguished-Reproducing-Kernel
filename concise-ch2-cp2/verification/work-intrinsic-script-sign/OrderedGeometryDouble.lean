import OrderedGeometryImage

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

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- A single compact zero after two steps determines a phase among
    arbitrary coded scalars. Neither norm one nor a skew equation is
    needed in this test. -/
theorem ordered_geometry_double_pole (r : ReturnsAt K e f o) (A : Rc) :
    let T := ordered_geometry_action r.spine A
    ordered_phase r.spine A ↔ ∃ u t, T e u ∧ T u t ∧ K e t o := by
  intro T
  obtain ⟨p,anc,_⟩ := geometry r
  constructor
  · intro ph
    obtain ⟨u,eu⟩ := ordered_geometry_total p A e
    obtain ⟨t,ut⟩ := ordered_geometry_total p A u
    have au := (ordered_geometry_mark p A u).mp eu
    have prod := scaled_value p (polar_code_radial au) ((ordered_geometry_scale p au u t).mp ut)
    obtain ⟨j,_,nj,_⟩ := (polar_code_neg p A).property
    obtain ⟨adj,unit,opp⟩ := (Cycle.output_iff r).mp ((ordered_phase_read r au nj).mp ph)
    have neg := (Cycle.edge_square p anc adj prod).mp (Cycle.orthogonal r adj unit opp)
    exact ⟨u,t,eu,ut,(compact_link r).mpr
      ((anchor_edge p.incidence p.moves anc (product_axis prod)).mpr ⟨o,p.origin,neg⟩)⟩
  rintro ⟨u,t,eu,ut,hit⟩
  have au := (ordered_geometry_mark p A u).mp eu
  have ru := polar_code_radial au
  have prod := scaled_value p ru ((ordered_geometry_scale p au u t).mp ut)
  obtain ⟨_,zo,neg⟩ := (anchor_edge p.incidence p.moves anc (product_axis prod)).mp
    ((compact_link r).mp hit)
  obtain rfl := p.pin zo
  obtain ⟨_,adj⟩ := adjoint_exists p ru
  obtain ⟨unit,opp⟩ := Cycle.root r adj ((Cycle.edge_square p anc adj prod).mpr neg)
  exact (ordered_phase_read r au ((polar_code_neg_read p au).mpr opp)).mpr
    ((Cycle.output_iff r).mpr ⟨adj,unit,opp⟩)

/-- The scalar read at one compact zero calibrates both homogeneous
    identities, for every operand and every input vector. -/
theorem ordered_geometry_scalar_products (r : ReturnsAt K e f o) (A : Rc) :
    let p := r.spine
    let T := ordered_geometry_action p A
    ordered_products p (ordered_scale p A) ↔ ∃ u t, T e u ∧ T u t ∧ K e t o := by
  intro p T
  refine Iff.trans ?_ (ordered_geometry_double_pole r A)
  constructor
  · intro good
    let U := (polar_code_one (Links K) e,polar_code_zero p)
    have ph := ((ordered_read r (ordered_scale p A)).mp good).1
    have eq : eqc (ordered_scale p A U).1 A := by
      obtain ⟨_,_,_,_,_,_,unit,_⟩ := polar_code_laws r
      exact unit A
    have R := polar_code_equivalence (Links K) e
    exact ⟨R.trans (R.symm (polar_code_conj p eq)) (R.trans ph.1 (polar_code_opposite p eq)),
      R.trans (R.symm (polar_code_prod p eq eq)) ph.2⟩
  exact fun ph => (ordered_products_iff r _).mpr
    ⟨A,ph,fun _ => (ordered_pair (Links K) e).refl _⟩

#print axioms ordered_geometry_double_pole
#print axioms ordered_geometry_scalar_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
