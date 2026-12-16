import NativePolarTransportMirror
import NativePolarTransportLabels
import NativePolarTransportLiftMetric
import NativePolarTransportGram

/-! Return the implicit unit and the arithmetic decoder to the original carrier. The user of a single reading need not choose any representative. -/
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

theorem on_flags (a : Anchor Q e) (ch : Flow.Channel Q e A) :
    Flow.Channel (FlagPlane Q e f) (east p) (Table A Flag.point) := by
  have l := flag_lift p
  rcases ch with q|s
  · left
    intro x y z
    exact (q _ _ _).trans (l.quadrance p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true).symm
  · right
    intro x y z
    exact (s _ _ _).trans (l.spread p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true).symm

theorem identify (a : Anchor Q e) (c : Abelian Q e f) (ch : Flow.Channel Q e A) :
    Equivalent Q (Flow.Contact A) ∧ (∀ x, Flow.UnitMark A x ↔ x=e) := by
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have v := (m.read (on_flags p a ch)).decodes
  exact (flag_lift p).decode (i:=east p) rfl v.contact v.unit

theorem decode (a : Anchor Q e) (c : Abelian Q e f) (ch : Flow.Channel Q e A) :
    Flow.Arithmetic Q e A ∧
    ∀ x y q t, Flow.Rebuild A x y q t ↔ GramAreas Q e f true x y q t := by
  obtain ⟨eq,u⟩ := identify p a c ch
  exact ⟨Flow.arithmetic eq u,fun x y q t =>
    (Flow.identify u (fun k => metric (Flow.Contact A) k true x y q t)).trans
      ((eq.metric e true x y q t).symm.trans (direct_gram p a true x y q t).symm)⟩

theorem gram_channels (a : Anchor Q e) :
    Flow.Channel Q e (AreaQuadrance Q e f true) ∧ Flow.Channel Q e (AreaSpread Q e f true) :=
  ⟨.inl fun _ _ _ => exists_congr fun _ => direct_gram p a true _ _ _ _,
   .inr fun _ _ _ => exists_congr fun _ => direct_gram p a true _ _ _ _⟩

theorem gram_values (a : Anchor Q e) (x y : X) :
    ∃ q t, GramAreas Q e f true x y q t ∧ ∀ u v, GramAreas Q e f true x y u v → u=q ∧ v=t := by
  obtain ⟨_,_,m,unique⟩ := metric_value p a x y
  exact ⟨_,_,(direct_gram p a true _ _ _ _).mpr m,fun _ _ g =>
    unique _ _ ((direct_gram p a true _ _ _ _).mp g)⟩

#print axioms on_flags
#print axioms identify
#print axioms decode
#print axioms gram_channels
#print axioms gram_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
