import NativeAntipodeCentre
import NativeAntipodeRatio

/-! A single opposite pair whose label is absent from the central row selects precisely the contact relation. All tests use the observed graph alone. -/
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

def TestPair (A : X → X → X → Prop) (x y : X) :=
  TableOpposite A x y ∧ ¬ ∃ z w, TableCentre A z ∧ Cut A x y z w

def Detected (A : X → X → X → Prop) (x y : X) :=
  ∃ r s, TestPair A r s ∧ Cut A r s x y

variable (h : FactorGeometry Q e f o) (hv : RowGraph Q e f o A)
include h hv

theorem antipode_test (neg : HalfTurn Q x y) : Q x y ↔ ¬ ∃ z, Cut A x y o z := by
  refine ⟨fun c ⟨z,t⟩ => h.spine.origin z ((contact_cut h hv c o z).mp t),?_⟩
  intro k
  obtain ⟨_,ra,l,_⟩ := form_value h.spine true x y
  rcases h.spine.split ra with n|n
  · exact (contact_level h.spine h.anchor l).mpr (h.spine.pin n)
  have away : ¬ Q x y := fun c => n (((contact_level h.spine h.anchor l).mp c).symm ▸ h.spine.origin)
  obtain ⟨q,t,m,_⟩ := h.arithmetic.values x y
  obtain ⟨z,u⟩ := antipode_labels h neg away m
  apply False.elim
  apply k
  rcases hv with v|v
  · exact ⟨z,q,(v x y q).mpr ⟨_,m⟩,(v o z q).mpr ⟨_,u⟩⟩
  exact ⟨z,t,(v x y t).mpr ⟨_,m⟩,(v o z t).mpr ⟨_,u⟩⟩

theorem test_iff (x y : X) : TestPair A x y ↔ HalfTurn Q x y ∧ Q x y := by
  constructor
  · rintro ⟨a,n⟩
    have d := (table_opposite_iff h hv x y).mp a
    exact ⟨d,(antipode_test h hv d).mpr fun ⟨z,c⟩ => n ⟨o,z,(centre_iff h hv o).mpr rfl,c⟩⟩
  rintro ⟨d,c⟩
  refine ⟨(table_opposite_iff h hv x y).mpr d,?_⟩
  rintro ⟨z,w,u,v⟩
  exact (antipode_test h hv d).mp c ⟨w,(centre_iff h hv z).mp u ▸ v⟩

theorem test_pair_exists : ∃ r s, TestPair A r s := by
  obtain ⟨_,r,z,_,add,hit⟩ := h.anchor
  exact ⟨r,e,(test_iff h hv r e).mpr ⟨(half_iff h.spine _ _).mpr (h.spine.pin z ▸ add),hit⟩⟩

theorem detected_exact : Equivalent (Detected A) Q := by
  obtain ⟨r,s,t⟩ := test_pair_exists h hv
  have cut {x y : X} (c : TestPair A x y) := contact_cut h hv ((test_iff h hv x y).mp c).2
  exact fun x y => ⟨fun ⟨_,_,k,d⟩ => (cut k x y).mp d,fun c => ⟨r,s,t,(cut t x y).mpr c⟩⟩

theorem geometry_unique (g : FactorGeometry P a i j) (w : RowGraph P a i j A) :
    Equivalent Q P ∧ e=a ∧ o=j := by
  obtain ⟨r,s,t⟩ := test_pair_exists h hv
  exact cut_overlap h hv g w ((test_iff h hv r s).mp t).2 ((test_iff g w r s).mp t).2

#print axioms TestPair
#print axioms Detected
#print axioms antipode_test
#print axioms test_iff
#print axioms test_pair_exists
#print axioms detected_exact
#print axioms geometry_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
