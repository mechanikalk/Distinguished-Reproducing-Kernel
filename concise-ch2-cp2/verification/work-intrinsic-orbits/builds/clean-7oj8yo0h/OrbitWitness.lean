import OrbitReport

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

namespace OrbitTest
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


/- No closure hypothesis enters finite activation. The output can move
   with the cut-off, even for the same pair and the same input. -/
theorem prefix_active (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : U=Entries F o ∨ RankTest.Readout F e o U)
    (g : LinkedPair (Entries F) M N) (mk : Mark (Links (Entries F)) e k) :
    let P := Links (Entries F)
    ∃ x y, U k x ∧ M x y ∧
      ∀ j, Mark P e j → Flow.Later P e j k → MotionTest.Fits P e U x j := by
  have d := r.source.diagonal.tests
  rcases t with rfl|v
  · obtain ⟨y,h⟩ := g.1.1 e
    exact ⟨e,y,first_row F r k,h,fun j mj _ => first_image F r j mj⟩
  obtain ⟨x,_,kx,w⟩ := finite_fit d ((trace_iff d).mp ((readout_iff F r).mp v)) mk
  obtain ⟨y,h⟩ := g.1.1 x
  exact ⟨x,y,kx,h,w⟩

/- Both concrete tables already fail the restriction to the two rows.
   In the second, every finite prefix of one readout admits images for
   every motion, yet no one image survives, even for the identity. -/
theorem recorded_boundary :
    VerifiedBit Concise.FieldModel.constructedTable (
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        LocalReturn F e f o ∧ (∃ x y, F x y ≠ F y x) ∧ (∀ U, ¬ RankTest.Readout F e o U) ∧
        ¬ TwoRows F e o ∧ ¬ Lift F e o) ∧
      (∃ (X : Type) (F : X → X → X) (e f o : X),
        let K := Entries F
        let P := Links K
        LocalReturn F e f o ∧ CentreRoots K ∧ GermInvariant K e o ∧
        ¬ TwoRows F e o ∧ ¬ Lift F e o ∧
        ∃ U, RankTest.Readout F e o U ∧
          ∀ M N, LinkedPair K M N →
            (∀ k, Mark P e k → ∃ x y, U k x ∧ M x y ∧
              ∀ j, Mark P e j → Flow.Later P e j k → MotionTest.Fits P e U x j) ∧
            ∀ y, ¬ Image P e U M y)) := by
  apply Concise.FieldModel.verify_proof
  constructor
  · obtain ⟨_,F,e,f,o,l,asym,_,_,_,_,none,_⟩ := RankTest.twisted_table
    have r := (ReflectionTest.local_iff F).mp l
    have bad : ¬ TwoRows F e o := fun ⟨U,t,_⟩ => none U t
    exact ⟨_,_,_,_,_,l,asym,none,bad,fun h => bad (lift_two F r h)⟩
  obtain ⟨_,r,roots,_,germ,_,⟨U,run,_,_,miss⟩,inv,_⟩ :=
    Concise.FieldModel.MotionModels.obstruction
  have bad : ¬ TwoRows _ _ _ :=
    fun h => inv ((rows_iff_invariant _ r).mp (two_cover _ r h)).2.2
  have read := (readout_iff _ r).mpr run
  refine ⟨_,_,_,_,_,(ReflectionTest.local_iff _).mpr r,roots,germ,bad,
    fun h => bad (lift_two _ r h),U,read,?_⟩
  intro M N g
  refine ⟨fun _ => prefix_active _ r (.inr read) g,?_⟩
  intro y img
  obtain ⟨x,_,_,hit⟩ := (consistent _ r (.inr read) g).mp img
  obtain ⟨c,a,live⟩ :=
    (simultaneous r ((trace_iff r.source.diagonal.tests).mp run)).mpr ⟨x,hit⟩
  exact (miss c _ a r.spine.unit).1 live

#print axioms prefix_active
#print axioms recorded_boundary
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
