import LocalWitness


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

/-- Read the old label d at e. Reproduce this reading by comparing
    the outputs of a pair in opposite orders. A diagonal input must
    admit a diagonal pair. -/
def pp_cells (K : X → X → X → Prop) (e : X) :=
  ∀ x y d, K x y d → ∃ a b s t u,
    K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ (x=y → a=b)

/-- Every scalar cube occurs in the column of the unit. -/
theorem pp_emit (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (cube : Cube (Links K) e a d) : ∃ b, K b e d := by
  obtain ⟨p,_,_,ag⟩ := geometry r
  obtain ⟨b,sum⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) ra
  have up := (p.incidence.projective_plus p.moves _ _ _).mpr sum
  exact ⟨b,(ag _ _ _).mpr ⟨a,⟨b,p.unit_pair up.2.1,up⟩,cube⟩⟩

/-- A symmetric old pair emits a label whose next reading is zero.
    It already exists before applying the new test. -/
theorem pp_pole (r : ReturnsAt K e f o) :
    ∃ x d, K x e d ∧ K e x d ∧ K d e o ∧ x≠e := by
  obtain ⟨p,anc,_,ag⟩ := geometry r
  obtain ⟨d,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨ad,dd⟩ := antipode_data p neg
  have mul := p.incidence.projective_times p.moves
  have cube : Cube (Links K) e d d :=
    ⟨e,(mul _ _ _).mpr dd,(mul _ _ _).mpr (p.unit_left ad.1)⟩
  obtain ⟨x,xe⟩ := pp_emit r ad.1 cube
  have de := (compact_link r).mpr (links_swap
    ((anchor_edge p.incidence p.moves anc ad.1).mpr ⟨o,p.origin,neg⟩))
  refine ⟨x,d,xe,(ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp xe) ad),de,?_⟩
  rintro rfl
  obtain ⟨z,w,zw,prod⟩ := (Temperature.diagonal r xe).1
  exact p.unit (anisotropic p (adjoint_unit p) zw (p.unit_left (.inl rfl)) prod neg p.origin).1

/-- A refinement of the old symmetric cell at the pole has
    distinct reversed outputs. No inequality is part of the test. -/
theorem pp_orthogonal (r : ReturnsAt K e f o) (c : pp_cells K e)
    (xy : K x y d) (de : K d e o) :
    ∃ a b s t, K a b s ∧ K b a t ∧ K s t o ∧ s≠t ∧ a≠b := by
  obtain ⟨a,b,s,t,u,ab,ba,st,du,_⟩ := c x y d xy
  obtain rfl := datum_functional r.datum _ _ _ _ de du
  have h : Cycle.OrthogonalOutputs K s t :=
    ⟨⟨a,b,ab,ba⟩,(compact_link r).mp st⟩
  have ne := (Cycle.orientations r h).1
  refine ⟨a,b,s,t,ab,ba,st,ne,?_⟩
  rintro rfl
  exact ne (datum_functional r.datum _ _ _ _ ab ba)

theorem pp_history (r : ReturnsAt K e f o) (c : pp_cells K e) : script_sign_history K := by
  obtain ⟨x,d,xe,_,de,_⟩ := pp_pole r
  obtain ⟨a,b,s,t,ab,ba,_,ne,_⟩ := pp_orthogonal r c xe de
  refine (script_sign_history_iff r).mpr ⟨⟨a,b,s,t,ab,ba,ne⟩,o,e,r.1.1,?_⟩
  intro y k yy
  obtain ⟨v,w,j,l,h,vw,wv,jl,kh,eq⟩ := c y y k yy
  obtain rfl := eq rfl
  obtain rfl := datum_functional r.datum _ _ _ _ vw wv
  exact ⟨v,j,h,vw,jl,kh⟩

#print axioms pp_cells
#print axioms pp_emit
#print axioms pp_pole
#print axioms pp_orthogonal
#print axioms pp_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
