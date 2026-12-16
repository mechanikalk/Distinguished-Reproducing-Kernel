import ReturnContactMeasure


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

/-- A unit factor has its adjoint as a two-sided inverse. -/
theorem rs_reverse_unit (p : Spine Q e f o) (unit : Times Q e f x y e) :
    Times Q e f y x e := by
  have nx := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr unit) p.unit).1
  obtain ⟨_,_,_,_,back,only⟩ := p.two_sided_inverse (product_axes unit).1 nx
  exact (only _ (.inl unit)).symm ▸ back

/-- Reversal of product order by the adjoint suffices. -/
theorem rs_product_unit (p : Spine Q e f o) (ux : UnitFactor Q e f x)
    (uy : UnitFactor Q e f y) (xy : Times Q e f x y z) : UnitFactor Q e f z := by
  obtain ⟨s,xs,u⟩ := ux
  obtain ⟨t,yt,v⟩ := uy
  obtain ⟨w,ts⟩ := p.product yt.1 xs.1
  obtain ⟨_,zw⟩ := p.product (product_axis xy) (product_axis ts)
  exact ⟨w,xs.product p yt xy ts,(p.mul_assoc (p.inverse_undo_right v xy) ts u zw).symm ▸ zw⟩

/-- A squared norm which is also unitary must be one. The norm
    sum 1 + b stays live, and b fixes it by left multiplication. -/
theorem rs_norm_unit (p : Spine Q e f o) (sq : SquareValue Q e f b)
    (ub : UnitFactor Q e f b) : b=e := by
  obtain ⟨z,adj,unit⟩ := ub
  have bz := adjoint_unique p adj (norm_square_fixed p sq)
  subst z
  have op := Seed.moves p.incidence p.moves
  obtain ⟨s,add⟩ := op.sum_exists p.origin (.inl rfl) adj.radial
  have live := norm_sum_live p (unit_square p) sq p.unit add
  obtain ⟨_,mul⟩ := p.product adj.radial add.1
  have eq := op.single p.origin (p.left_dist add (p.unit_right adj.radial) unit mul)
    (op.commute p.origin add)
  exact p.cancel_right live (eq ▸ mul : Times Q e f b s s) (p.unit_left add.1)

/-- On a unitary target, the positive part of a polar return is
    forced to be one. In particular every such target has a unit half. -/
theorem rs_unit_halves (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a) :
    ∀ a, UnitFactor Q e f a →
      ∃ d u, Adjoint Q e f d u ∧ Times Q e f d u e ∧ Times Q e f u a d := by
  intro a ua
  obtain ⟨_,_,ay⟩ := id ua
  have na := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ay) p.unit).1
  obtain ⟨b,d,c,sq,ud,dd,cb⟩ := pol a ua.radial na
  obtain ⟨j,cj,inv⟩ := rs_product_unit p ud ud dd
  have back := rs_reverse_unit p inv
  have uj : UnitFactor Q e f j := ⟨c,cj.reverse p,back⟩
  have be := rs_norm_unit p sq (rs_product_unit p uj ua (p.inverse_undo back cb))
  subst b
  obtain rfl := p.incidence.rays.single cb (p.unit_right cj.radial)
  obtain ⟨u,du,unit⟩ := ud
  exact ⟨d,u,du,unit,p.inverse_undo (rs_reverse_unit p unit) dd⟩

theorem rs_phase_unanchored (p : Spine Q e f o)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a) :
    ∃ i, AxialPhase Q e f o i :=
  phase_of_halves p (rs_unit_halves p pol)

theorem rs_phase (p : Spine Q e f o) (_anc : Anchor Q e)
    (pol : ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d c, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d d c ∧ Times Q e f c b a) :
    ∃ i, AxialPhase Q e f o i :=
  rs_phase_unanchored p pol

#print axioms rs_reverse_unit
#print axioms rs_product_unit
#print axioms rs_norm_unit
#print axioms rs_unit_halves
#print axioms rs_phase_unanchored
#print axioms rs_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
