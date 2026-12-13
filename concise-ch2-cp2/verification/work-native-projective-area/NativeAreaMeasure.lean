import NativeAreaRatio

/-! An arbitrary nondegenerate pair suffices. The signed reading measures the reciprocal at the opposite input for the second branch. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

theorem any_pair (clean : ¬ Q e e) (left : Secant Q e f x y u r)
    (right : Secant Q e f x y w s) (before : Area Q e f u w a) (nz : ¬ Origin Q a)
    (after : Area Q e f r s c) : Ratio Q e f x y z ↔ Times Q e f z a c := by
  refine ⟨fun g => wedge_image p ((ratio_iff p clean x y z).mp g) (secant_forces p left)
    (secant_forces p right) before after,?_⟩
  exact fun t => .inl ⟨_,_,_,_,_,_,before,nz,left,right,after,t⟩

def SignedRatio (Q : X → X → Prop) (e f : X) (b : Bool) (x y z : X) :=
  if b then Ratio Q e f x y z else
    ∃ o, Origin Q o ∧ ∃ w, AddPoint Q e f x w o ∧
      ∃ d, Ratio Q e f w y d ∧ NativeIncidencePlane.Reciprocal Q e f d z

theorem signed_ratio (clean : ¬ Q e e) (b : Bool) :
    Agree (SignedRatio Q e f b) (Dual Q e b) := by
  intro x y z
  apply Iff.trans _ (signed_volume p b x y z)
  cases b
  · exact exists_congr fun _ => and_congr Iff.rfl (exists_congr fun w =>
      and_congr Iff.rfl (exists_congr fun d => and_congr (ratio_iff p clean w y d) Iff.rfl))
  · exact ratio_iff p clean x y z

theorem signed_unique (clean : ¬ Q e e) (b : Bool) (x y : X) :
    AxisValue Q e (SignedRatio Q e f b x y) := by
  obtain ⟨z,rz,u,unique⟩ := p.dual_value b x y
  exact ⟨z,rz,(signed_ratio p clean b x y z).mpr u,
    fun _ a => unique _ ((signed_ratio p clean b x y _).mp a)⟩

#print axioms SignedRatio

#print axioms any_pair
#print axioms signed_ratio
#print axioms signed_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
