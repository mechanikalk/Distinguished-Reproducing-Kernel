import RepeatAction

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

open Common (Restrict)

/- The second sign has a pole even before constructing any
   representative functions on the point type. -/
theorem opposite_pole (r : ReturnsAt K e f o) : Pole (HeightPartner K) := by
  have p := r.spine
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  have u := (mul _ _ _).mpr (p.unit_left re)
  have z := (mul _ _ _).mpr (p.times_zero_left (zero_axis p.origin))
  have plus := ops.plus_zero re p.origin
  have row : ConstantRow (HeightPartner K) o e := fun y =>
    (r.source.height_negative o y e).mpr
      ⟨e,⟨o,pair_zero_left p y,(add _ _ _).mpr (ops.commute p.origin plus)⟩,
        e,⟨e,u,u⟩,.inr u⟩
  have hole : HeightPartner K e e o := (r.source.height_negative e e o).mpr
    ⟨o,⟨e,p.unit_pair re,(add _ _ _).mpr plus⟩,o,⟨o,z,z⟩,.inl ⟨p.origin,p.origin⟩⟩
  exact ⟨o,e,row,o,e,hole,row⟩

theorem signed (r : ReturnsAt K e f o) :
    Agree K (Dual (Links K) e true) ∧ Agree (HeightPartner K) (Dual (Links K) e false) ∧
    (∀ L, Partners K L e f o ↔ Agree L (HeightPartner K)) ∧
    WholeComparison K ∧ ¬ Pole K ∧ Pole (HeightPartner K) ∧ ¬ WholeComparison (HeightPartner K) := by
  have w := datum_full r.datum
  have b := r.source.bounds_iff.mpr r
  have n := opposite_pole r
  exact ⟨exact_graph r (fun _ _ => Iff.rfl),r.source.height_negative,
    fun _ => ⟨fun v => (joint_partners_iff.mp v).2.2.2,
      fun v => joint_partners_iff.mpr ⟨r.source,b.1,b.2,v⟩⟩,
    w,whole_no_pole w,n,fun v => whole_no_pole v n⟩

/- Both signs and both phases on the same input type. The uniqueness
   of four readings is row equality, with no stability premise. -/
theorem coordinates (r : ReturnsAt K e f o) (h : Reports K e o) :
    let Q := Links K
    (∀ c, (∀ x y z, K x y z → ∃ w, Times Q e f c z w ∧ K x y w) ↔ c=e) ∧
    RaySpread Q e e f e ∧ (∀ x, ¬ Origin Q x → ∃ y, RaySpread Q e x y e) ∧
    (¬ ∃ x y z, RaySpread Q e x y e ∧ RaySpread Q e x z e ∧ RaySpread Q e y z e) ∧
    ∃ i j, i≠j ∧ Adjoint Q e f i j ∧ HalfTurn Q i j ∧
      (∀ t, CoordinateRecovery Q e f o t ↔ t=i ∨ t=j) ∧
      (∀ x, ∃ a b c d, FourReadings Q e f i x a b c d) ∧
      (∀ a b c d, (∃ x, FourReadings Q e f i x a b c d) ↔
        Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ Adjoint Q e f c c ∧ Adjoint Q e f d d) ∧
      ∀ x y a b c d a' b' c' d', FourReadings Q e f i x a b c d →
        FourReadings Q e f i y a' b' c' d' → (SameRow Q x y ↔ a=a' ∧ b=b' ∧ c=c' ∧ d=d') := by
  intro Q
  obtain ⟨ef,perp,no⟩ := spread_rank r.spine
  obtain ⟨i,j,_,_,ne,adj,opp,_,_,_,_,_,_,_,_,all,_⟩ := central_pair r.source (roots r h)
  obtain ⟨read,build⟩ := four_readings_domain ((all i).mpr (.inl rfl))
  exact ⟨r.scale_only,ef,perp,no,i,j,ne,adj,opp,all,read,build,
    fun _ _ _ _ _ _ _ _ _ _ => four_readings_rows ((all i).mpr (.inl rfl))⟩

#print axioms opposite_pole
#print axioms signed
#print axioms coordinates

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
