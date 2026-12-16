import ReturnGroup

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

namespace SymReturn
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

/- Test the whole state by genuine involutions fixing its two marks.
   Every readout is tested by the same involution. -/
theorem common_test (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t) :
    let K := Entries F
    ∃ D, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧ D o o ∧ D e e ∧
      ¬ Transport K D ∧ ¬ Corresponds D K K ∧
      ∀ U, RankTest.Readout F e o U →
        let S := Redo K e U
        (Transport S D ↔ ¬ ∃ z, Intersects (Links K) e U z) ∧
        (Corresponds D S S ↔ ¬ ∃ z, Intersects (Links K) e U z) := by
  intro K
  obtain ⟨D,cov,rig,inv,doo,dee,nt,nc⟩ := forbidden_swap r cp
  refine ⟨D,cov,rig,inv,doo,dee,nt,nc,?_⟩
  intro U read S
  have both (miss : ¬ ∃ z, Intersects (Links K) e U z) :=
    tiny_symmetry ((Survival.singleton_iff F r cp read).mp miss) cov rig doo dee
  refine ⟨⟨?_,fun no => (both no).1⟩,⟨?_,fun no => (both no).2⟩⟩
  · intro h hit
    have v := back_on_hit r cp read hit
    exact nt ⟨cov.1,cov.2,fun a b z => (v _ _ _).trans ((h.2.2 a b z).trans (v _ _ _).symm)⟩
  intro h hit
  have v := back_on_hit r cp read hit
  exact nc ⟨cov,fun a b c => (v _ _ _).trans ((h.2 a b c).trans (v _ _ _).symm)⟩

theorem lift_neg {p q : Prop} (h : p ↔ q) : (¬ ¬ p) ↔ ¬ ¬ q :=
  ⟨fun a no => a (fun v => no (h.mp v)),fun a no => a (fun v => no (h.mpr v))⟩

/- Symmetry equality is tested on ordinary comparison labels and
   separately with all three slots moving. No equality of functions or
   of predicates is used in either statement. -/
theorem transport_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∀ D, Transport S D ↔ Transport K D) ↔ Agree K (fun x y z => ¬ ¬ S x y z) := by
  intro K S
  constructor
  · intro h
    obtain ⟨D,_,_,_,_,_,nt,_,test⟩ := common_test r cp
    exact (regular_iff r cp read).mpr (fun miss =>
      nt ((h D).mp ((test U read).1.mpr miss)))
  intro eq D
  refine ⟨fun g => ⟨g.1,g.2.1,?_⟩,transport_forward r cp read⟩
  exact fun dx dy z => (eq _ _ _).trans ((lift_neg (g.2.2 dx dy z)).trans (eq _ _ _).symm)

theorem correspond_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∀ D, Corresponds D S S ↔ Corresponds D K K) ↔ Agree K (fun x y z => ¬ ¬ S x y z) := by
  intro K S
  constructor
  · intro h
    obtain ⟨D,_,_,_,_,_,_,nc,test⟩ := common_test r cp
    exact (regular_iff r cp read).mpr (fun miss =>
      nc ((h D).mp ((test U read).2.mpr miss)))
  intro eq D
  refine ⟨fun g => ⟨g.1,?_⟩,graph_forward r cp read⟩
  exact fun dx dy dz => (eq _ _ _).trans ((lift_neg (g.2 dx dy dz)).trans (eq _ _ _).symm)

/- Even the one-sided implication restricted to marked involutions
   suffices for full symmetry equality, including non-functional graphs. -/
theorem restricted_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∀ D, RigidMap D → (∀ x y, D x y → D y x) → D o o → D e e →
      Corresponds D S S → Corresponds D K K) ↔
      (∀ M N, LinkedPair S M N ↔ LinkedPair K M N) := by
  intro K S
  apply Iff.trans _ (paired_iff F r cp read).symm
  constructor
  · intro h miss
    obtain ⟨D,_,rig,inv,doo,dee,_,nc,test⟩ := common_test r cp
    exact nc (h D rig inv doo dee ((test U read).2.mpr miss))
  exact fun nn D _ _ _ _ => ((correspond_iff r cp read).mpr
    ((regular_iff r cp read).mpr nn) D).mp

#print axioms common_test
#print axioms lift_neg
#print axioms transport_iff
#print axioms correspond_iff
#print axioms restricted_iff

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
