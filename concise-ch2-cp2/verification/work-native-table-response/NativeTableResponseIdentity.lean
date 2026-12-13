import NativeTableResponseTimed
import NativeTableResponsePath

/-! When one of the motions is the identity, all order choices coincide. This fixes every label on the marked column. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem advance_identity : Advance Q e U Eq x y ↔ Advance Q e Eq U x y := by
  constructor
  · rintro ⟨r,_,b,rfl,h,s⟩
    exact ⟨r,b,b,h,rfl,s⟩
  · rintro ⟨r,b,_,h,rfl,s⟩
    exact ⟨r,x,b,rfl,h,s⟩

theorem path_identity : Path Q e U Eq z t ↔ Run Q e U Eq z t := by
  refine ⟨fun r => ?_,Run.path⟩
  have pair : Run Q e U Eq z t ∧ Run Q e Eq U z t := by
    refine r (fun x y => Run Q e U Eq x y ∧ Run Q e Eq U x y)
      ⟨start _ _ _ _,start _ _ _ _⟩ ?_
    intro x y v w prev adv tick
    have a : Advance Q e U Eq x v := adv.elim id advance_identity.mpr
    exact ⟨prev.2.next a tick,prev.1.next (advance_identity.mp a) tick⟩
  exact pair.1

theorem path_unit (p : Spine Q e f o) (a : Anchor Q e) (resp : Responds Q e K)
    (sample : Sample Q e f K) (rx : Radial Q e x)
    (ex : Plus Q e f e x h) (hh : Times Q e f h h t) (th : Times Q e f t h w) :
    K x e z ↔ z=w := by
  obtain ⟨D,d,dx⟩ := p.moves.dilations x rx
  have i := identity_dilation Q
  have same : SameProbes Q e e e e := fun _ _ => Iff.rfl
  exact (resp D Eq x e e d i dx rfl (.inl rfl) same z).trans
    ((exists_congr fun _ => and_congr Iff.rfl path_identity).trans
      ((stop_iff p a sample).trans (return_iff p d i dx rfl
        (p.unit_right rx) (p.unit_left rx) ex ex hh th)))

#print axioms advance_identity
#print axioms path_identity
#print axioms path_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
