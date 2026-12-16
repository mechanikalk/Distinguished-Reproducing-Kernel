import RowsTurnSign

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

theorem rows_turn_negative (p : Spine Q e f o)
    (xu : Cycle.Plane Q e f o x u) (yv : Cycle.Plane Q e f o y v) (t : X) :
    Dual Q e false x y t ↔ Dual Q e false u v t :=
  exists_congr fun _ => and_congr
    (exists_congr fun z => and_congr (Cycle.plane_pair p xu yv z) Iff.rfl) Iff.rfl

/-- Every representative of the turned first mark is off the first ray. -/
theorem rows_turn_first (p : Spine Q e f o) (turn : Cycle.Plane Q e f o e u) :
    ¬ ∃ t, ProjectiveScale Q e t e u := by
  have same := (Cycle.plane_bridge p).same_row turn (Cycle.plane_move p).1
  rintro ⟨t,rt,M,v,d,de,dx,row⟩
  exact Cycle.plane_nonscalar p ⟨t,rt,M,v,d,de,dx,fun z => (row z).trans (same z)⟩

theorem rows_turn_transport (law : ReturnsAt K e f o) :
    Transport K (Cycle.Plane (Links K) e f o) :=
  ⟨Cycle.plane_total law.spine,Cycle.plane_onto law.spine,fun a b t => Cycle.plane_kernel law a b t⟩

theorem rows_turn_square (p : Spine Q e f o) (x z : X) :
    (∃ y, Cycle.Plane Q e f o x y ∧ Cycle.Plane Q e f o y z) ↔ IntrinsicSum Q x z o :=
  (Cycle.plane_square p x z).trans (half_iff p x z)

/-- The sign of the area at the marks distinguishes the spatial
    quarter-turn from every central square root of the half-turn. -/
theorem rows_turn_noncentral (law : ReturnsAt K e f o) :
    ¬ CentralMotion K (Cycle.Plane (Links K) e f o) := by
  have p := law.spine
  intro ctr
  have ef := (Cycle.plane_move p).1
  obtain ⟨w,fw⟩ := Cycle.plane_total p f
  have sq : SquaresTo K (Cycle.Plane (Links K) e f o) (HalfTurn (Links K)) := by
    intro x y u v xy yu xv
    exact (halfturn_bridge p).same_row ((Cycle.plane_square p x u).mp ⟨y,xy,yu⟩) xv
  exact rows_turn_no_central_unit law ctr sq ef fw ((rows_turn_area p ef fw e).mp (unit_area p))

/-- The turn of the recovered grid is simultaneously an onto transport of
    both tables and of signed area. Its square is intrinsic negation. -/
theorem rows_turn_operator (law : ReturnsAt K e f o) :
    let Q := Links K
    let R := Cycle.Plane Q e f o
    let L := Dual Q e false
    let T := fun x y z => ∃ a b, R x a ∧ R y b ∧ K a b z
    Transport K R ∧ Transport L R ∧ Transport (Area Q e f) R ∧ R e f ∧ R o o ∧
    (∀ u, R e u → ¬ ∃ i, ProjectiveScale Q e i e u) ∧ ¬ CentralMotion K R ∧
    (∀ x z, (∃ y, R x y ∧ R y z) ↔ IntrinsicSum Q x z o) ∧
    (∀ x z, (∃ u y v, R x u ∧ R u y ∧ R y v ∧ R v z) ↔ SameRow Q x z) ∧
    (∀ x y u v a b, R x u → R y v → Projective.pairing Q e u y a →
      Projective.pairing Q e x v b → Plus Q e f a b o) ∧
    WholeComparison T ∧ Expands K T := by
  intro Q R L T
  have p := law.spine
  have t := rows_turn_transport law
  obtain ⟨whole,grow,oo⟩ := FrameJoint.collected_motion law t.1
    (fun _ _ _ _ z xu yv => t.2.2 xu yv z)
  exact ⟨t,⟨t.1,t.2.1,fun xu yv => rows_turn_negative p xu yv⟩,
    ⟨t.1,t.2.1,fun xu yv => rows_turn_area p xu yv⟩,(Cycle.plane_move p).1,oo,
    fun _ => rows_turn_first p,rows_turn_noncentral law,rows_turn_square p,Cycle.plane_fourth p,
    fun _ _ _ _ _ _ => Cycle.plane_skew p,whole,grow⟩

#print axioms rows_turn_negative
#print axioms rows_turn_first
#print axioms rows_turn_transport
#print axioms rows_turn_square
#print axioms rows_turn_noncentral
#print axioms rows_turn_operator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
