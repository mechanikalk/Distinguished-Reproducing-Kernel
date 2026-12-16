import BinaryTable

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

namespace Binary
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

theorem fold (p : Law Q e f o) :
    let K := Dual Q e true
    Law (Links K) e f o ∧ VerifiedBit K (Law Q e f o) ∧
    VerifiedBit K (Law (Links K) e f o) ∧
    VerifiedBit K (∀ {Y : Type} {a b c : Y} (R : Y → Y → Prop),
      Law R a b c ↔ ∃ T, Equivalent R (Links T) ∧ Repeat.Law T a b c) := by
  intro K
  obtain ⟨k,h⟩ := recover p
  have q := reflect (Q:=Links K) (fun _ _ => Iff.rfl) h
  have record := (datum_returns_at k.1).source.verified
  exact ⟨q,(record _).mpr p,(record _).mpr q,(record _).mpr (@Binary.criterion)⟩

/- The scale is fixed at e. Changing the marked unit can change the
   actual entries, with a correspondence supplied in either case. -/
theorem select (Q : X → X → Prop) (p : Law Q e f o) :
    let K := Dual Q e true
    Start Q e f o ∧ Commute Q ∧ Abelian Q e f ∧
    Equivalent Q (Links K) ∧ Repeat.Law K e f o ∧
    (∀ L, (Equivalent Q (Links L) ∧ Repeat.Law L e f o) ↔ Agree L K) ∧
    (∀ L a b c, Equivalent Q (Links L) → Repeat.Law L a b c →
      c=o ∧ (Agree K L ↔ e=a) ∧ (∃ D, Corresponds D K L) ∧
      ∀ D, Corresponds D K L ↔ Bridge Q Q D ∧ D e a) ∧
    IntrinsicChart K e f o ∧ PointLogic K ∧ CentreRoots K ∧
    Agree K (Common.Shared K e) ∧ Repeat.Law (Common.Shared K e) e f o ∧
    (∀ U, Driven.Script (Links K) e U → Agree K (Redo K e U)) ∧
    Agree (HeightPartner K) (Dual Q e false) ∧
    (∀ L, Partners K L e f o ↔ Agree L (HeightPartner K)) ∧
    WholeComparison K ∧ ¬ Pole K ∧ Pole (HeightPartner K) ∧ ¬ WholeComparison (HeightPartner K) ∧
    Law (Links K) e f o ∧ VerifiedBit K (Law Q e f o) ∧ VerifiedBit K (Law (Links K) e f o) := by
  intro K
  have s := (start.mp p).1
  obtain ⟨k,h⟩ := recover p
  have eq := edges k
  obtain ⟨chart,logic,roots,_,same,next,each,_,_,_,⟨_,partner,one,whole,safe,pole,no⟩,_⟩ :=
    Repeat.select K h
  obtain ⟨back,bit,bit',_⟩ := fold p
  exact ⟨s,s.2.1,(commute_abelian s.1.spine).mp s.2.1,eq,h,fun _ => unique p,
    fun _ _ _ _ => compare p,chart,logic,roots,same,next,fun _ u => (each _ u).1,
    fun x y z => (partner x y z).trans ((eq.dual e false) x y z).symm,
    one,whole,safe,pole,no,back,bit,bit'⟩

#print axioms fold
#print axioms select

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
