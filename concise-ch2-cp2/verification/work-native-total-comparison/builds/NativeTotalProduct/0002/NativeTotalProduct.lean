import NativeTotalAction

/-! The image of the unit determines the scalar action on its line. Testing the same motions against the links reads the pairing. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def SymmetryProduct (K : X → X → X → Prop) (e o x y z : X) :=
  Radial (Links K) e y ∧
    ((x=o ∧ z=o) ∨ ∃ M N, LinkedPair K M N ∧ M e x ∧ M y z)

def SymmetryPairing (K : X → X → X → Prop) (e x y z : X) :=
  Radial (Links K) e z ∧ ∀ M N t u, LinkedPair K M N → M e t → M y u →
    (Links K x u ↔ Links K z t)

theorem total_product (d : Datum K e f o) :
    Agree (SymmetryProduct K e o) (Times (KernelEdges K) e f) := by
  intro x y z
  apply Iff.trans _ (reach_apply_iff d.spine (datum_reach d))
  exact and_congr ((datum_links d).radial e y) (or_congr Iff.rfl
    (exists_congr fun _ => exists_congr fun _ => and_congr (total_action d) Iff.rfl))

theorem total_product_value (d : Datum K e f o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y) :
    AxisValue (Links K) e (SymmetryProduct K e o x y) := by
  have r := (datum_links d).radial e
  obtain ⟨z,h⟩ := d.spine.product ((r x).mp rx) ((r y).mp ry)
  exact ⟨z,(r z).mpr (product_axis h),(total_product d x y z).mpr h,
    fun t u => d.spine.incidence.rays.single ((total_product d x y t).mp u) h⟩

theorem total_pairing (d : Datum K e f o) :
    Agree (SymmetryPairing K e) (Projective.pairing (KernelEdges K) e) := by
  have h := datum_links d
  intro x y z
  apply Iff.trans _ (reach_test_iff d.spine (datum_reach d))
  refine and_congr (h.radial e z) ⟨?_,?_⟩
  · rintro g t u ⟨M,N,m,a,b⟩
    exact (h x u).symm.trans ((g M N t u ((total_action d).mpr m) a b).trans (h z t))
  intro g M N t u m a b
  exact (h x u).trans ((g t u ⟨M,N,(total_action d).mp m,a,b⟩).trans (h z t).symm)

theorem total_pairing_value (d : Datum K e f o) (x y : X) :
    AxisValue (Links K) e (SymmetryPairing K e x y) := by
  obtain ⟨z,r,h,k⟩ := pair_value d.spine x y
  exact ⟨z,((datum_links d).radial e z).mpr r,(total_pairing d x y z).mpr h,
    fun t u => k t ((total_pairing d x y t).mp u)⟩

#print axioms SymmetryProduct
#print axioms SymmetryPairing
#print axioms total_product
#print axioms total_product_value
#print axioms total_pairing
#print axioms total_pairing_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
