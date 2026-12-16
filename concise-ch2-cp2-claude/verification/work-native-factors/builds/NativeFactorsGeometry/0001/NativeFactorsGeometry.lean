import NativeFactorsArea
import NativeFactorsBack

/-! Take contact from the factor table and compare it to the input. No commutativity or transpose condition enters this geometric test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def FactorGeometry (Q : X → X → Prop) (e f o : X) :=
  let H := DrawFactor Q e f o
  Equivalent (Touches H o) Q ∧ FactorStrip H e f o

theorem FactorGeometry.spine (g : FactorGeometry Q e f o) : Spine Q e f o :=
  spine_under g.1 g.2.spine

theorem FactorGeometry.anchor (g : FactorGeometry Q e f o) : Anchor Q e :=
  anchor_under g.1 g.2.anchor

theorem factor_geometry (s : Start Q e f o) : FactorGeometry Q e f o :=
  let t := drawn_form s.1.spine
  ⟨fun x y => (factor_contact s t x y).symm,(factor_recover s t).1.1⟩

theorem geometry_test :
    FactorGeometry Q e f o ∧ CommonProbe Q (LiftTable Q e f o) ↔ Start Q e f o := by
  refine ⟨fun ⟨g,v⟩ => lift_start g.spine g.anchor v,fun s => ?_⟩
  have k := (start_fibre s).common
  have eq := lift_volume s.1.spine s.from_contact
  obtain ⟨x,y,b,⟨a,w⟩,d⟩ := k
  exact ⟨factor_geometry s,x,y,b,⟨_,(eq _ _ _).mpr w⟩,fun _ h => d _ ((eq _ _ _).mp h)⟩

theorem geometry_flip :
    FactorGeometry Q e f o ∧ Exchangeable (DrawFactor Q e f o) ↔ Start Q e f o := by
  refine ⟨fun ⟨g,v⟩ => ?_,fun s => ⟨factor_geometry s,factor_transpose s (drawn_form s.1.spine)⟩⟩
  have b := g.1
  have u : FactorFixed (DrawFactor Q e f o) e f o :=
    ⟨g.2,fun x y z => (drawn_form g.spine x y z).trans
      ((b.form e true x y z).symm.trans (drawn_form g.2.spine _ _ _).symm)⟩
  exact start_equiv (FactorDatum.start ⟨u,v⟩) b

#print axioms FactorGeometry
#print axioms FactorGeometry.spine
#print axioms FactorGeometry.anchor
#print axioms factor_geometry
#print axioms geometry_test
#print axioms geometry_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
