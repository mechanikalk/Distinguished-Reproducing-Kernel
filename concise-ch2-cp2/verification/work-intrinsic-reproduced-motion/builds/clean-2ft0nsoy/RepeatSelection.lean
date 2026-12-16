import RepeatLaw
import RepeatSigns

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

theorem again (p : Law K e f o) :
    let S := Common.Shared K e
    Law S e f o ∧ Agree S (Common.Shared S e) ∧ VerifiedBit S (Law S e f o) ∧
    VerifiedBit S (∀ L : X → X → X → Prop, Law L e f o →
      Law (Common.Shared L e) e f o) := by
  intro S
  have q := Repeat.along p ((Repeat.criterion K).mp p).2.2
  obtain ⟨r,_,v⟩ := (Repeat.criterion S).mp q
  exact ⟨q,v,(r.source.verified _).mpr q,(r.source.verified _).mpr
    (fun _ t => Repeat.along t ((Repeat.criterion _).mp t).2.2)⟩

theorem iterate (p : Law K e f o) :
    ∃ A : Nat → X → X → X → Prop, A 0 = K ∧ ∀ n,
      A n.succ = Common.Shared (A n) e ∧ Agree K (A n) ∧ Law (A n) e f o ∧
      VerifiedBit (A n) (Law (A n) e f o) := by
  let A := Nat.rec (motive:=fun _ => X → X → X → Prop) K (fun _ L => Common.Shared L e)
  refine ⟨A,rfl,fun n => ⟨rfl,?_⟩⟩
  induction n with
  | zero => exact ⟨fun _ _ _ => Iff.rfl,p,(((Repeat.criterion K).mp p).1.source.verified _).mpr p⟩
  | succ n ih =>
    obtain ⟨q,_,v,_⟩ := Repeat.again ih.2.1
    obtain ⟨_,_,g⟩ := (Repeat.criterion _).mp ih.2.1
    exact ⟨fun x y z => (ih.1 x y z).trans (g x y z),q,v⟩

/- No permutation, choice of representatives, or stream of actual
   points is a premise. The motion is a total relation on both sides.
   Every script is tested over the incidence of the current table. -/
theorem select (K : X → X → X → Prop) (p : Law K e f o) :
    let Q := Links K
    let S := Common.Shared K e
    IntrinsicChart K e f o ∧ PointLogic K ∧ CentreRoots K ∧
    (∀ x y, AxisValue Q e (K x y)) ∧ Agree K S ∧ Law S e f o ∧
    (∀ U, Script Q e U → Agree K (Redo K e U) ∧ Law (Redo K e U) e f o ∧
      ∃ z, Intersects Q e U z ∧ Radial Q e z ∧ ∀ y, Intersects Q e U y → y=z) ∧
    (∀ D, Corresponds D S S ↔ Corresponds D K K) ∧
    (∀ D, Corresponds D K K → D f f →
      (∀ x y, D x y → SameRow Q x y) ∨ (∀ x y, D x y → Twin Q e f x y)) ∧
    (∃ x y a b, Twin Q e f x y ∧ x≠y ∧ ∀ L, Agree K L →
      Corresponds (Twin Q e f) L L ∧ L x a b ∧ ¬ L y a b) ∧
    (Agree K (Dual (Links K) e true) ∧ Agree (HeightPartner K) (Dual (Links K) e false) ∧
    (∀ L, Partners K L e f o ↔ Agree L (HeightPartner K)) ∧
    WholeComparison K ∧ ¬ Pole K ∧ Pole (HeightPartner K) ∧ ¬ WholeComparison (HeightPartner K)) ∧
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
  intro Q S
  obtain ⟨r,h,a⟩ := (Repeat.criterion K).mp p
  exact ⟨r.source.intrinsic_chart,r.source.point_logic,roots r h,ActionFrame.value r,a,
    (Repeat.again p).1,fun _ sc => ⟨returns p sc,Repeat.along p (returns p sc),hits p sc⟩,
    ((Repeat.combined K).mp p).2.2.2.1,fun _ => actions r h,uniform r h,signed r,
    coordinates r h⟩

#print axioms again
#print axioms iterate
#print axioms select

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
