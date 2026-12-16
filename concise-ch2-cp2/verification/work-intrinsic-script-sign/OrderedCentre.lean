import OrderedBase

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

/-- The first mark of any central comparison symmetry reads its
    entire action on rows, including the norm of the multiplier. -/
theorem ordered_central_read (r : ReturnsAt K e f o) (g : CentralMotion K D) (ea : D e a) :
    UnitFactor (Links K) e f a ∧
    ∀ x u, D x u → ProjectiveScale (Links K) e a x u := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨b,fb⟩ := g.1.1 f
  have grid := (rows_turn_coincide p).mp ((rows_turn_central_iff r g.1 ea fb).mp g)
  have norm := (axes_norm p (Transport.links g.1) ea fb anc).1
  obtain ⟨_,aj⟩ := adjoint_exists p grid.2.1
  obtain ⟨_,prod⟩ := p.product aj.radial aj.1
  exact ⟨⟨_,aj,pair_unique p (line_pair p aj.radial aj prod) norm ▸ prod⟩,
    rows_turn_pinned r g.1 ea fb grid⟩

theorem ordered_central_scale (r : ReturnsAt K e f o)
    (unit : UnitFactor (Links K) e f a) :
    CentralMotion K (ProjectiveScale (Links K) e a) := by
  obtain ⟨p,_,ab,ag⟩ := geometry r
  obtain ⟨b,adj,mul⟩ := unit
  refine rows_turn_scale_central r ?_ (fun _ _ h => h)
  refine ⟨scale_full p adj.radial,?_,?_⟩
  · intro y
    obtain ⟨x,yx⟩ := scale_full p adj.1 y
    exact ⟨x,rows_turn_inverse_scale p mul yx⟩
  intro x y u v xu yv t
  refine (ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun k => and_congr (Cycle.rotate_pair p ab adj mul xu yv k) Iff.rfl) Iff.rfl

theorem ordered_central_mark (p : Spine Q e f o) (ra : Radial Q e a) :
    ProjectiveScale Q e a e a := by
  obtain ⟨_,dil,de⟩ := p.moves.dilations a ra
  exact ⟨ra,_,a,dil,de,de,fun _ => Iff.rfl⟩

/-- The graph of a squared multiplier is exactly the two-step graph,
    with the original endpoint, even for repeated row labels. -/
theorem ordered_scale_square (p : Spine Q e f o) (aa : Times Q e f a a b) :
    ProjectiveScale Q e b x y ↔
      ∃ z, ProjectiveScale Q e a x z ∧ ProjectiveScale Q e a z y := by
  obtain ⟨i,j,gx⟩ := p.cover x
  have sc := p.incidence.projective_scale p.moves
  constructor
  · intro h
    obtain ⟨u,v,bu,bv,gy⟩ := scaled_axes p gx h
    obtain ⟨z,xz⟩ := scale_full p (product_axes aa).1 x
    obtain ⟨c,d,ac,ad,gz⟩ := scaled_axes p gx xz
    obtain ⟨_,cu⟩ := p.product (product_axes aa).1 (product_axis ac)
    obtain ⟨_,dv⟩ := p.product (product_axes aa).1 (product_axis ad)
    exact ⟨z,xz,(sc _ _ _).mpr ⟨(product_axes aa).1,_,_,_,_,gz,
      (p.mul_assoc aa ac bu cu).symm ▸ cu,(p.mul_assoc aa ad bv dv).symm ▸ dv,gy⟩⟩
  rintro ⟨_,xz,zy⟩
  obtain ⟨_,_,ac,ad,gz⟩ := scaled_axes p gx xz
  obtain ⟨_,_,cu,dv,gy⟩ := scaled_axes p gz zy
  exact (sc _ _ _).mpr ⟨product_axis aa,_,_,_,_,gx,p.associate aa ac cu,p.associate aa ad dv,gy⟩

#print axioms ordered_central_read
#print axioms ordered_central_scale
#print axioms ordered_central_mark
#print axioms ordered_scale_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
