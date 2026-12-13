import NativePolarTransportDecode
import NativePolarTransportResponse
import NativePolarTransportSurvey

/-! Recover both signed area laws on the original carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable (p : Spine Q e f o)
include p

theorem signed_equations (a : Anchor Q e) (c : Abelian Q e f) (sign : Bool) :
    Agree (SignedRatio Q e f sign) (Dual Q e sign) ∧
    Agree (SignedVolume Q e f sign) (Dual Q e sign) := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  constructor
  · apply (l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a sign).mp
    intro u v w
    exact (l.signed_ratio p (a:=east p) (b:=north p) (x:=u) (y:=v) (z:=w) rfl rfl sign).symm.trans
      (AreaLaw.signed_ratio m.panel (m.bootstrap.clean _) sign u v w)
  · apply (l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a sign).mp
    intro u v w
    exact (l.signed_volume p (a:=east p) (b:=north p) (x:=u) (y:=v) (z:=w) rfl rfl sign).symm.trans
      (AreaLaw.signed_volume m.panel sign u v w)

theorem dual_value (a : Anchor Q e) (c : Abelian Q e f) (sign : Bool) (x y : X) :
    AxisValue Q e (Dual Q e sign x y) := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨v,rfl⟩ := l.onto y
  obtain ⟨w,r,val,unique⟩ := m.panel.dual_value sign u v
  have eq := fun t => l.dual p (a:=east p) (b:=north p) (c:=center p)
    (x:=u) (y:=v) (z:=t) rfl rfl rfl a sign
  refine ⟨_,l.radial r,(eq w).mp val,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := l.onto z
  exact fun g => congrArg Flag.point (unique t ((eq t).mpr g))

#print axioms signed_equations
#print axioms dual_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
