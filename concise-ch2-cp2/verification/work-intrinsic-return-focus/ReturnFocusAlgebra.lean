import ReturnResidualSolution
import ReturnResidualModels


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

/-- At a unitary endpoint the norm factor is one, hence the single
    unitary step is uniquely determined. -/
theorem fc_on_unit (p : Spine Q e f o) (sq : SquareValue Q e f b)
    (ud : UnitFactor Q e f d) (ua : UnitFactor Q e f a)
    (db : Times Q e f d b a) : d=a := by
  obtain ⟨j,adj,dj⟩ := ud
  have jd := rs_reverse_unit p dj
  have uj : UnitFactor Q e f j := ⟨d,adj.reverse p,jd⟩
  have be := rs_norm_unit p sq (rs_product_unit p uj ua (p.inverse_undo jd db))
  subst b
  exact p.incidence.rays.single (p.unit_right adj.radial) db

/-- A live product d b cannot intertwine a quarter-turn with its
    reverse if d commutes with the turn and b is a squared norm. -/
theorem fc_block (p : Spine Q e f o) (adj : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (sq : SquareValue Q e f b) (comm : CommutesAt Q e f i d)
    (db : Times Q e f d b y) (ny : ¬ Origin Q y)
    (iy : Times Q e f i y u) (yj : Times Q e f y j u) : False := by
  obtain ⟨nd,nb⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr db) ny
  obtain ⟨_,id',di⟩ := comm
  obtain ⟨_,ib⟩ := p.product adj.radial (product_axes db).2
  obtain ⟨_,bj⟩ := p.product (product_axes db).2 adj.1
  have left := mul_chain p di ib (p.associate id' db iy)
  obtain rfl := PencilMoves.cancel_factor p.incidence.rays nd left (mul_chain p db bj yj)
  exact rs_square_block p adj ij neg sq nb ib bj

/-- The commutator i x − x i intertwines i with its reverse j.
    Excluding live intertwiners suffices for centrality. -/
theorem fc_centre (p : Spine Q e f o) (adj : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (block : ∀ {y u}, Times Q e f i y u → Times Q e f y j u → Origin Q y) :
    ScalarCentre Q e f i := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨k,ii⟩ := p.product adj.radial adj.radial
  obtain ⟨_,jj⟩ := p.product adj.1 adj.1
  obtain rfl := opposite_factors p neg neg ii jj
  have central : ScalarCentre Q e f k :=
    rs_minus p (ops.commute p.origin (p.left_dist neg ii ij (p.times_zero_right adj.radial)))
  intro x z ix
  have rx := (product_axes ix).2
  obtain ⟨_,xj⟩ := p.product rx adj.1
  obtain ⟨_,add⟩ := ops.sum_exists p.origin (product_axis ix) (product_axis xj)
  obtain ⟨_,kx⟩ := p.product (product_axis ii) rx
  obtain ⟨_,zj⟩ := p.product (product_axis ix) adj.1
  obtain ⟨_,iy⟩ := p.product adj.radial add.1
  obtain ⟨_,yj⟩ := p.product add.1 adj.1
  have left := p.left_dist add (mul_chain p ii ix kx) (mul_chain p ix xj zj) iy
  have right := p.right_dist add zj (p.associate xj jj (central kx)) yj
  obtain rfl := ops.single p.origin left (ops.commute p.origin right)
  obtain rfl := p.pin (block iy yj)
  obtain ⟨_,xi⟩ := p.product rx adj.radial
  have eq := ops.cancel p.origin (ops.commute p.origin add)
    (ops.commute p.origin (p.left_dist neg xi xj (p.times_zero_right rx)))
  exact eq.symm ▸ xi

/-- Given a quarter-turn, a single unitary step in the polar
    decomposition suffices to lift unitary commutation to all scalars. -/
theorem fc_abelian (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d b a)
    (phase : AxialPhase Q e f o i)
    (unit : ∀ {a b}, UnitFactor Q e f a → UnitFactor Q e f b → CommutesAt Q e f a b) :
    Abelian Q e f := by
  have center : ScalarCentre Q e f i := by
    obtain ⟨j,adj,ij,neg⟩ := phase
    apply fc_centre p adj ij neg
    intro y u iy yj
    rcases p.split (product_axes yj).1 with h|ny
    · exact h
    obtain ⟨b,d,sq,ud,db⟩ := pol y (product_axes yj).1 ny
    exact (fc_block p adj ij neg sq (unit ⟨j,adj,ij⟩ ud) db ny iy yj).elim
  have promote {t} (rt : Radial Q e t)
      (all : ∀ {u}, UnitFactor Q e f u → CommutesAt Q e f t u) :
      ScalarCentre Q e f t := by
    intro x z tx
    refine skew_total p rt ?_ phase center tx
    exact fun a h => skew_commute p rt (fun {x y} b m => all ⟨y,b,m⟩) a h
  have first {u} (a : UnitFactor Q e f u) : ScalarCentre Q e f u :=
    promote a.radial (fun b => unit a b)
  intro x y z xy
  have rx := (product_axes xy).1
  exact promote rx (fun a => ScalarCentre.at_point p (first a) a.radial rx) xy

#print axioms fc_on_unit
#print axioms fc_block
#print axioms fc_centre
#print axioms fc_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
