import NativeAreaStep

/-! A secant exists exactly on the chart domain for the direction determined by the implicit equation. -/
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

theorem sample_exists (clean : ¬ Q e e) (reg : ¬ Q x y) (w v : X) :
    ∃ h a s r j, Sample Q e f x y w v h a s r j := by
  obtain ⟨_,m,g,k⟩ := p.toPanel
  obtain ⟨a,h,base,nh,ax⟩ := (chart_domain p x y).mpr reg
  obtain ⟨t,d,u,s,nt,tv,xd,top,ns⟩ := step_exists p clean base nh v
  obtain ⟨b,sb⟩ := chart_total p top ns
  obtain ⟨r,ar⟩ := m.point_solve g a b
  obtain ⟨c,hw⟩ := m.gram_multiple g k ax.1 w
  obtain ⟨j,tc⟩ := m.gram_multiple g k tv.1 c
  exact ⟨h,a,s,r,j,base,nh,ax,ns,t,d,u,b,c,nt,tv,xd,top,sb,ar,hw,tc⟩

theorem secant_iff (clean : ¬ Q e e) (x y w v : X) :
    Secant Q e f x y w v ↔ ¬ Q x y ∧ Stretch Q e f x y w v := by
  constructor
  · intro test
    refine ⟨?_,secant_forces p test⟩
    obtain ⟨_,_,_,_,_,g,_⟩ := test
    exact (regular_iff p x y).mp ⟨_,g.base,g.here⟩
  · rintro ⟨reg,st⟩
    obtain ⟨_,_,_,_,_,g⟩ := sample_exists p clean reg w v
    exact ⟨_,_,_,_,_,g,(sample_iff p g).mpr st⟩

theorem secant_total (clean : ¬ Q e e) (reg : ¬ Q x y) (w : X) :
    ∃ v, Secant Q e f x y w v := by
  obtain ⟨_,st⟩ := stretch_exists p x y w
  exact ⟨_,(secant_iff p clean _ _ _ _).mpr ⟨reg,st⟩⟩

#print axioms sample_exists
#print axioms secant_iff
#print axioms secant_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
