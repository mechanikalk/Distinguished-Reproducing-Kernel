import ReturnResidualOpposite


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

/-- Squaring a factor that commutes with i preserves that property. -/
theorem rs_square_commute (p : Spine Q e f o) (sym : CommutesAt Q e f i d)
    (dd : Times Q e f d d c) : CommutesAt Q e f i c := by
  obtain ⟨z,iz,zi⟩ := sym
  obtain ⟨y,zy⟩ := p.product (product_axis iz) (product_axes dd).2
  exact ⟨y,mul_chain p iz dd zy,p.associate dd zi (mul_chain p zi iz zy)⟩

/-- Cancel the common motion on the left. An intertwiner would
    descend to a forbidden square, even in a noncommutative plane. -/
theorem rs_block (p : Spine Q e f o) (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a)
    (a : Adjoint Q e f i j) (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (unit : ∀ {d}, UnitFactor Q e f d → CommutesAt Q e f i d)
    (iy : Times Q e f i y u) (yj : Times Q e f y j u) : Origin Q y := by
  rcases p.split (product_axes yj).1 with h|ny
  · exact h
  obtain ⟨b,d,c,sq,un,dd,cb⟩ := pol y (product_axes yj).1 ny
  obtain ⟨nc,nb⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr cb) ny
  obtain ⟨k,ic,ci⟩ := rs_square_commute p (unit un) dd
  obtain ⟨l,ib⟩ := p.product a.radial (product_axes cb).2
  obtain ⟨m,bj⟩ := p.product (product_axes cb).2 a.1
  have cl := mul_chain p ci ib (p.associate ic cb iy)
  have cm := mul_chain p cb bj yj
  obtain rfl := PencilMoves.cancel_factor p.incidence.rays nc cl cm
  exact (rs_square_block p a ij neg sq nb ib bj).elim

/-- The commutator i x − x i intertwines i with its reverse.
    The preceding obstruction thus makes the quarter-turn central. -/
theorem rs_centre (p : Spine Q e f o) (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧
        Times Q e f d d c ∧ Times Q e f c b a)
    (phase : AxialPhase Q e f o i)
    (unit : ∀ {d}, UnitFactor Q e f d → CommutesAt Q e f i d) :
    ScalarCentre Q e f i := by
  obtain ⟨j,a,ij,neg⟩ := phase
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨k,ii⟩ := p.product a.radial a.radial
  obtain ⟨t,jj⟩ := p.product a.1 a.1
  obtain rfl := opposite_factors p neg neg ii jj
  have central : ScalarCentre Q e f k :=
    rs_minus p (ops.commute p.origin (p.left_dist neg ii ij (p.times_zero_right a.radial)))
  intro x z ix
  have rx := (product_axes ix).2
  obtain ⟨l,xj⟩ := p.product rx a.1
  obtain ⟨y,add⟩ := ops.sum_exists p.origin (product_axis ix) (product_axis xj)
  obtain ⟨m,kx⟩ := p.product (product_axis ii) rx
  obtain ⟨n,zj⟩ := p.product (product_axis ix) a.1
  obtain ⟨u,iy⟩ := p.product a.radial add.1
  obtain ⟨v,yj⟩ := p.product add.1 a.1
  have left := p.left_dist add (mul_chain p ii ix kx) (mul_chain p ix xj zj) iy
  have right := p.right_dist add zj (p.associate xj jj (central kx)) yj
  obtain rfl := ops.single p.origin left (ops.commute p.origin right)
  obtain rfl := p.pin (rs_block p pol a ij neg unit iy yj)
  obtain ⟨w,xi⟩ := p.product rx a.radial
  have eq := ops.cancel p.origin (ops.commute p.origin add)
    (ops.commute p.origin (p.left_dist neg xi xj (p.times_zero_right rx)))
  exact eq.symm ▸ xi

#print axioms rs_square_commute
#print axioms rs_block
#print axioms rs_centre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
