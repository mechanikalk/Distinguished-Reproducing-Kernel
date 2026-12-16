import RayCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- Every nonzero direction has a representative on each old
    diagonal. The needed scalar norm comes from the original table. -/
theorem move_radius (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (ww : K w w d) :
    ∃ b y, ProjectiveScale (Links K) e b x y ∧ K y y d := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨a,_,xx,_⟩ := pair_value p x x
  obtain ⟨c,_,pair,_⟩ := pair_value p w w
  obtain ⟨_,ra,_,ai,_⟩ := p.two_sided_inverse xx.1 ((diagonal_live p xx).mp nx)
  have norm := square_inverse p (unit_central ab) (diagonal_square p anc xx) ai
  obtain ⟨_,ci⟩ := p.product pair.1 ra
  obtain ⟨b,_,adj,prod⟩ := square_product p (unit_central ab) (diagonal_square p anc pair) norm ci
  obtain ⟨u,su⟩ := scale_full p adj.radial e
  obtain ⟨y,sy⟩ := scale_full p adj.radial x
  have uu := square_scale p (p.unit_pair (.inl rfl)) su adj prod
  have yy := ray_scaled p ab su sy uu xx (p.associate ci (ab ai) (p.unit_right pair.1))
  exact ⟨b,y,sy,Range.copy_entry r ww pair yy⟩

theorem scaled_perp (p : Spine Q e f o) (perp : Projective.pairing Q e x y o)
    (sx : ProjectiveScale Q e a x u) (sy : ProjectiveScale Q e b y v) :
    Projective.pairing Q e u v o := by
  have k := square_zero_flip p (scale_pairing_left p sx perp (p.times_zero_right sx.1))
  exact square_zero_flip p (scale_pairing_left p sy k (p.times_zero_right sy.1))

/-- The two tests can individually be met on the very same diagonal
    in every returning state. Their witnesses can differ. -/
theorem separate_cells (r : ReturnsAt K e f o) (ww : K w w d) :
    (∃ x z, K x x d ∧ Cycle.Exchange (Links K) e f x z ∧ K x z e) ∧
    (∃ x y z, K x x d ∧ Cycle.Exchange (Links K) e f x z ∧
      Cycle.Plane (Links K) e f o x y ∧ K y z e) := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  have zero {x y} (a : Projective.pairing (Links K) e x y o) : K x y e :=
    Range.copy_entry r (r.1.1 y) (pair_zero_left p y) a
  have ee : Radial (Links K) e e := .inl rfl
  constructor
  · obtain ⟨_,x,sx,k⟩ := move_radius r p.unit ww
    obtain ⟨z,s⟩ := exchange_total p x
    have ef := pair_grid p (p.row_zero ee) (p.incidence.mark p.origin)
      (adjoint_zero p) (adjoint_unit p) (p.times_zero_right ee) (p.times_zero_left ee)
      (op.plus_zero (zero_axis p.origin) p.origin)
    have sz := (exchange_scale p (reflection r).2.2.1 s _).mp sx
    exact ⟨x,z,k,s,zero (scaled_perp p ef sx sz)⟩
  obtain ⟨v,gv⟩ := p.incidence.make p.moves ee ee
  obtain ⟨n,neg⟩ := op.solve p.origin ee (zero_axis p.origin)
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨u,gu⟩ := p.incidence.make p.moves rn ee
  have vu : Cycle.Plane (Links K) e f o v u := ⟨e,e,n,gv,neg,gu⟩
  have uv := pair_grid p gu gv (adjoint_unit p) (adjoint_unit p)
    (p.unit_right rn) (p.unit_right ee) (op.commute p.origin neg)
  obtain ⟨_,x,sx,k⟩ := move_radius r (live_axis p gv) ww
  obtain ⟨y,t⟩ := plane_total p x
  obtain ⟨z,s⟩ := exchange_total p x
  have sv : Cycle.Exchange (Links K) e f v v := ⟨e,e,gv,gv⟩
  exact ⟨x,y,z,k,s,t,zero (scaled_perp p uv (plane_scale p vu t sx)
    ((exchange_scale p sv s _).mp sx))⟩

#print axioms move_radius
#print axioms scaled_perp
#print axioms separate_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
