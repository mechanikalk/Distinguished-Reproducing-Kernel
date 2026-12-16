import ContactSplit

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

namespace Contact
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

theorem criterion (Q : X → X → Prop) :
    Test Q e f ∧ (¬ ∀ x y, Q x y) ↔
      ∃ o K, Equivalent Q (Links K) ∧ Repeat.Law K e f o := by
  constructor
  · rintro ⟨h,proper⟩
    obtain ⟨o,p⟩ := recover h proper
    exact ⟨o,(Binary.criterion Q).mp p⟩
  rintro ⟨o,k,eq,l⟩
  have p := Binary.reflect eq l
  exact ⟨forget p,fun all => p.1.1 o (all o o)⟩

theorem unmarked (Q : X → X → Prop) :
    ((∃ e f, Test Q e f) ∧ (¬ ∀ x y, Q x y)) ↔
      ∃ K, Equivalent Q (Links K) ∧ ∃ e f o, Repeat.Law K e f o := by
  constructor
  · rintro ⟨⟨_,_,h⟩,proper⟩
    obtain ⟨_,p⟩ := recover h proper
    exact (Binary.unmarked Q).mp ⟨_,_,_,p⟩
  intro q
  obtain ⟨_,_,o,h⟩ := (Binary.unmarked Q).mpr q
  exact ⟨⟨_,_,forget h⟩,fun all => h.1.1 o (all o o)⟩

theorem verified (h : Test Q e f ∧ (¬ ∀ x y, Q x y)) (P : Prop) :
    VerifiedBit (Dual Q e true) P ↔ P := by
  obtain ⟨_,p⟩ := recover h.1 h.2
  exact (datum_returns_at (Binary.recover p).1.1).source.verified P

theorem fold (h : Test Q e f ∧ (¬ ∀ x y, Q x y)) :
    let K := Dual Q e true
    (Test (Links K) e f ∧ (¬ ∀ x y, Links K x y)) ∧
    VerifiedBit K (Test Q e f) ∧ VerifiedBit K (¬ ∀ x y, Q x y) ∧
    VerifiedBit K (∀ {Y : Type} {a b : Y} (R : Y → Y → Prop),
      Test R a b ∧ (¬ ∀ x y, R x y) ↔ ∃ c T, Equivalent R (Links T) ∧ Repeat.Law T a b c) := by
  intro K
  obtain ⟨o,p⟩ := recover h.1 h.2
  have q := (Binary.fold p).1
  exact ⟨⟨forget q,fun all => q.1.1 o (all o o)⟩,
    (verified h _).mpr h.1,(verified h _).mpr h.2,(verified h _).mpr (@Contact.criterion)⟩

theorem select (Q : X → X → Prop) (h : Test Q e f ∧ (¬ ∀ x y, Q x y)) :
    let K := Dual Q e true
    (∀ x y, Q x y → Q y x) ∧ (∀ x, ¬ Q x x) ∧
    Commute Q ∧ Abelian Q e f ∧ PointLogic K ∧ Equivalent Q (Links K) ∧
    Agree (HeightPartner K) (Dual Q e false) ∧
    WholeComparison K ∧ ¬ Pole K ∧ Pole (HeightPartner K) ∧ ¬ WholeComparison (HeightPartner K) ∧
    (Test (Links K) e f ∧ (¬ ∀ x y, Links K x y)) ∧
    VerifiedBit K (Test Q e f) ∧ VerifiedBit K (¬ ∀ x y, Q x y) ∧
    ∃ o, Origin Q o ∧ (∀ z, Origin Q z → z=o) ∧ ContactSlide Q e f o ∧ Anchor Q e ∧
      Start Q e f o ∧ Binary.Law Q e f o ∧ IntrinsicChart K e f o ∧
      Repeat.Law K e f o ∧ Agree K (Common.Shared K e) ∧
      (∀ L, (Equivalent Q (Links L) ∧ Repeat.Law L e f o) ↔ Agree L K) ∧
      (∀ L a b c, Equivalent Q (Links L) → Repeat.Law L a b c →
        c=o ∧ (Agree K L ↔ e=a) ∧ (∃ D, Corresponds D K L) ∧
        ∀ D, Corresponds D K L ↔ Bridge Q Q D ∧ D e a) ∧
      VerifiedBit K (Origin Q o) ∧ VerifiedBit K (ContactSlide Q e f o) := by
  intro K
  obtain ⟨o,p⟩ := recover h.1 h.2
  obtain ⟨s,c,comm,eq,law,one,all,chart,logic,_,same,_,_,signed,_,whole,safe,pole,no,_⟩ :=
    Binary.select Q p
  have g := p.1.geometry
  have slide : ContactSlide Q e f o := p.1.2.2.2.2.2.2
  obtain ⟨next,bit,live,_⟩ := fold h
  exact ⟨fun _ _ => g.spine.symmetric,Polar.clean g.spine g.anchor,c,comm,logic,eq,
    signed,whole,safe,pole,no,next,bit,live,o,g.spine.origin,fun _ z => g.spine.pin z,
    slide,g.anchor,s,p,chart,law,same,one,all,
    (verified h _).mpr g.spine.origin,(verified h _).mpr slide⟩

#print axioms criterion
#print axioms unmarked
#print axioms verified
#print axioms fold
#print axioms select

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
