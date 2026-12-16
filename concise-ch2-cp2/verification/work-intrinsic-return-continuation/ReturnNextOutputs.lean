import ReturnNextInverse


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

variable {L : X → X → X → Prop}

/-- Every output of the reciprocal table occurs in the unit
    column of the compact table, even at the pole. -/
theorem nx_positive (du : Partners K L e f o) (cell : L x y u) : ∃ b, K b e u := by
  have r := datum_returns_at du.1
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨a,_,read⟩ := (sd_pair_dual du x y u).mp cell
  change ∃ d, Cube (Links K) e a d ∧ ((Origin (Links K) d ∧ Origin (Links K) u) ∨
    Projective.inverse (Links K) e d u) at read
  obtain ⟨_,cube,inv⟩ := read
  obtain ⟨_,_,rb,cy,other⟩ := nx_invert p ab cube
  have eq := nx_reciprocal p (nx_swap_inverse p ab other) (nx_swap_inverse p ab inv)
  exact pp_emit r rb (eq ▸ cy)

theorem nx_negative (du : Partners K L e f o) (cell : K x y u) : ∃ b, L b e u := by
  obtain ⟨p,_,ab,ag⟩ := geometry (datum_returns_at du.1)
  obtain ⟨_,_,cube⟩ := (ag _ _ _).mp cell
  obtain ⟨a,d,ra,cy,inv⟩ := nx_invert p ab cube
  have op := Seed.moves p.incidence p.moves
  obtain ⟨b,s⟩ := op.solve p.origin ra (.inl rfl)
  have minus := (p.incidence.projective_plus p.moves _ _ _).mpr (op.commute p.origin s)
  exact ⟨b,(sd_pair_dual du _ _ _).mpr ⟨a,⟨b,p.unit_pair minus.1,minus⟩,
    d,cy,nx_swap_inverse p ab inv⟩⟩

/-- The two tables have exactly the same directed pairs of
    reverse outputs. The witnessing endpoints may change. -/
theorem nx_outputs (du : Partners K L e f o) :
    (∃ x y, K x y u ∧ K y x v) ↔ ∃ x y, L x y u ∧ L y x v := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have g := sd_pair_dual du
  constructor
  · rintro ⟨x,y,xy,yx⟩
    obtain ⟨b,be⟩ := nx_negative du xy
    obtain ⟨w,_,ew,_⟩ := dual_value p anc ab false e b
    have eq := adjoint_unique p (nx_reverse p anc ab ((g _ _ _).mp be) ew)
      (Cycle.flip r xy yx)
    exact ⟨b,e,be,(g _ _ _).mpr (eq ▸ ew)⟩
  rintro ⟨x,y,xy,yx⟩
  obtain ⟨b,be⟩ := nx_positive du xy
  obtain ⟨w,eb⟩ := Escape.table_value r e b
  have eq := adjoint_unique p (Cycle.flip r be eb)
    (nx_reverse p anc ab ((g _ _ _).mp xy) ((g _ _ _).mp yx))
  exact ⟨b,e,be,eq ▸ eb⟩

#print axioms nx_positive
#print axioms nx_negative
#print axioms nx_outputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
