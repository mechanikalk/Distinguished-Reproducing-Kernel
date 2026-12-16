import RankModel
import RankTwist
import RankAsymmetry
import RankRecover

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

namespace RankTest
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


/- A nontrivial involution has already forced two fixed coefficients
   on each axis. This still does not provide a direction of unit norm. -/
theorem twisted_table :
    ∃ (X : Type) (F : X → X → X) (e f o : X),
      LocalReturn F e f o ∧ (∃ x y, F x y ≠ F y x) ∧ ¬ CentreRoots (Entries F) ∧
      (∃ i w, PlaneAt (Links (Entries F)) e f o i w) ∧
      (∀ i w, PlaneAt (Links (Entries F)) e f o i w →
        ∀ b, Adjoint (Links (Entries F)) e f b b → ¬ Times (Links (Entries F)) e f b b w) ∧
      (∀ x y, F (F x y) (F y x) ≠ o) ∧ (∀ U, ¬ Readout F e o U) ∧ ¬ UnitLaw F e o := by
  obtain ⟨X,F,e,f,o,l,h,bad⟩ := model_gap Concise.FieldModel.Twist.exists_twist
  have r := (ReflectionTest.local_iff F).mp l
  have none : ∀ x y, F (F x y) (F y x) ≠ o :=
    fun x y k => bad ((any_loop F r).mpr ⟨x,y,k⟩)
  refine ⟨X,F,e,f,o,l,h,bad,(asymmetric_iff F r).mp h,?_,none,?_,
    fun law => bad (anchor_pin F r law).1⟩
  · intro i w g b hb sq
    exact bad ((centre_loop F r).mpr ((square_iff F r g).mpr ⟨b,hb,sq⟩))
  rintro U ⟨⟨x,k,_⟩,_⟩
  exact none x e k

/- The reverse-label equation succeeds on the untwisted extension.
   Its nonreturning readout is a failure of the other clause. -/
theorem unfilled_table :
    ∃ (X : Type) (F : X → X → X) (e f o : X),
      LocalReturn F e f o ∧ (∃ x, F (F x e) (F e x) = o) ∧
      GermInvariant (Entries F) e o ∧
      (∃ U, Readout F e o U ∧ ∀ c a, ¬ Left (Entries F) e U c e a) ∧ ¬ UnitLaw F e o := by
  obtain ⟨_,r,roots,_,germ,_,⟨U,t,_,_,miss⟩,_,_,bad⟩ :=
    Concise.FieldModel.MotionModels.obstruction
  refine ⟨_,_,_,_,_,(ReflectionTest.local_iff _).mpr r,(centre_loop _ r).mp roots,
    germ,⟨U,(readout_iff _ r).mpr t,?_⟩,fun s => bad ((recover _ r).mp s)⟩
  exact fun c a => (miss c _ a r.spine.unit).1

theorem recorded_boundary :
    VerifiedBit Concise.FieldModel.constructedTable (
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        LocalReturn F e f o ∧ (∃ i w, PlaneAt (Links (Entries F)) e f o i w) ∧
        (∀ x y, F (F x y) (F y x) ≠ o) ∧ ¬ UnitLaw F e o) ∧
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        LocalReturn F e f o ∧ (∃ x, F (F x e) (F e x) = o) ∧ ¬ UnitLaw F e o)) := by
  apply Concise.FieldModel.verify_proof
  obtain ⟨_,_,_,_,_,l,_,_,plane,_,absent,_,fail⟩ := twisted_table
  obtain ⟨_,_,_,_,_,v,loop,_,_,miss⟩ := unfilled_table
  exact ⟨⟨_,_,_,_,_,l,plane,absent,fail⟩,⟨_,_,_,_,_,v,loop,miss⟩⟩

#print axioms twisted_table
#print axioms unfilled_table
#print axioms recorded_boundary
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
