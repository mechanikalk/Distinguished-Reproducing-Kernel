import ReturnFibreProgress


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

/-- For any candidate second table, reverse the first point by the
    intrinsic sum and read the compact table. The second output is forced
    by inversion away from the pole and by the origin at the pole. -/
theorem kc_reciprocal (r : ReturnsAt K e f o) {L : X → X → X → Prop} :
    Partners K L e f o ↔ ∀ x y z, L x y z ↔ ∃ a d,
      IntrinsicSum (Links K) x a o ∧ K a y d ∧
      ((Origin (Links K) d ∧ Origin (Links K) z) ∨ Projective.inverse (Links K) e d z) := by
  obtain ⟨p,_,_,ag⟩ := geometry r
  have read (x y z : X) : Dual (Links K) e false x y z ↔ ∃ a d,
      IntrinsicSum (Links K) x a o ∧ K a y d ∧ FlipLabel (Links K) e d z := by
    obtain ⟨v,yv⟩ := (negate_bridge p).left y
    have turn {a : X} (xa : IntrinsicSum (Links K) x a o) (d : X) :
        Dual (Links K) e true x v d ↔ K a y d := by
      refine Iff.trans ?_ (ag a y d).symm
      exact exists_congr fun _ => and_congr
        (exists_congr fun j => and_congr (negate_pairing p xa (negate_reverse p yv) j) Iff.rfl)
        Iff.rfl
    refine (opposite_label p yv x z).trans ?_
    constructor
    · rintro ⟨d,g,flip⟩
      obtain ⟨a,xa⟩ := (negate_bridge p).left x
      exact ⟨a,d,xa,(turn xa d).mp g,flip⟩
    rintro ⟨a,d,xa,g,flip⟩
    exact ⟨d,(turn xa d).mpr g,flip⟩
  constructor
  · exact fun du x y z => (sd_pair_dual du x y z).trans (read x y z)
  intro law
  obtain ⟨sp,anc,ab,compact⟩ := datum_iff.mp r.datum
  exact partners_iff.mpr ⟨sp,anc,ab,compact,fun x y z =>
    (law x y z).trans ((read x y z).symm.trans ((datum_links r.datum).dual e false x y z))⟩

#print axioms kc_reciprocal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
