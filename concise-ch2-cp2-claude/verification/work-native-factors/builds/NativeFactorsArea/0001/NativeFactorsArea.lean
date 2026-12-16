import NativeFactorsDirection
import NativeFactorsForm
import NativeFactorsFibre

/-! Area of transported directions is exactly the earlier compact label construction. A common comparison in a single occupied cell suffices for scalar commutation. -/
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

variable (p : Spine Q e f o) (a₀ : Anchor Q e)
include p a₀

theorem lift_vector (m : RowChart Q e f o x y u) (w z : X) :
    ContactLift Q o x y u w z ↔ ChartVector Q e o x y u w z :=
  (contact_lift p a₀ m w z).trans (m.vector p a₀ w z).symm

theorem lift_volume : Agree (LiftTable Q e f o) (ChartVolume Q e f o) := by
  intro x y z
  constructor
  · refine fun l => ⟨?_,fun u g w => g.1.all p a₀ w⟩
    rcases l with ⟨n,b⟩|⟨_,_,_,m,r,s,b⟩
    · exact .inl ⟨fun ⟨_,c⟩ => n ⟨_,c.1⟩,b⟩
    exact .inr ⟨_,_,_,m.finite p a₀,(lift_vector p a₀ m _ _).mp r,
      (lift_vector p a₀ m _ _).mp s,b⟩
  rintro ⟨⟨n,b⟩|⟨_,_,_,m,r,s,b⟩,_⟩
  · exact .inl ⟨fun ⟨_,c⟩ => n ⟨_,c.finite p a₀⟩,b⟩
  exact .inr ⟨_,_,_,m.1,(lift_vector p a₀ m.1 _ _).mpr r,(lift_vector p a₀ m.1 _ _).mpr s,b⟩

theorem lift_start (h : CommonProbe Q (LiftTable Q e f o)) : Start Q e f o := by
  have cp : CommonProbe Q (ChartVolume Q e f o) := by
    obtain ⟨x,y,k,⟨z,c⟩,g⟩ := h
    exact ⟨x,y,k,⟨_,(lift_volume p a₀ x y z).mp c⟩,
      fun _ t => g _ ((lift_volume p a₀ _ _ _).mpr t)⟩
  obtain ⟨_,_,ho,_,r,s⟩ := a₀
  exact ⟨weak_sketch_iff.mpr p,fibre_commute p cp,(contact_iff p).mpr ⟨_,_,ho,r,s⟩⟩

omit p a₀ in
theorem lift_dual (s : Start Q e f o) : Agree (LiftTable Q e f o) (Dual Q e true) :=
  fun x y z => (lift_volume s.1.spine s.from_contact x y z).trans (chart_dual s _ _ _)

#print axioms lift_vector
#print axioms lift_volume
#print axioms lift_start
#print axioms lift_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
