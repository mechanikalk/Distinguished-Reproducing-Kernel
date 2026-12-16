import NativeAreaSample

/-! Every admissible nonzero step gives the very same inverse transport. The test only compares a scaled chord with a scaled input. -/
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

theorem sample_iff (g : Sample Q e f x y w v h a s r j) :
    Scale Q e f s r j ↔ Stretch Q e f x y w v := by
  obtain ⟨_,m,rf,pr⟩ := p.toPanel
  apply Iff.trans _ (slope_iff p g.base g.ax)
  constructor
  · intro edge k l b c d u z vy ak wk vk lb hc
    obtain ⟨_,jk⟩ := m.pairing_exists rf pr j k
    exact (sample_column p g vy ak wk vk lb hc edge jk jk).mp rfl
  · intro sl
    obtain ⟨_,_,_,_,_,_,_,_,_,sb,_⟩ := g.chord
    obtain ⟨_,edge⟩ := m.gram_multiple rf pr sb.1 r
    apply scale_replace p edge
    apply probe_row p
    intro k _ _ nk jk
    obtain ⟨_,vy⟩ := m.pairing_exists rf pr v y
    obtain ⟨_,ak⟩ := m.pairing_exists rf pr a k
    obtain ⟨_,wk⟩ := m.pairing_exists rf pr w k
    obtain ⟨_,vk⟩ := m.pairing_exists rf pr v k
    obtain ⟨_,lb⟩ := m.product_exists rf pr (gram_axis vy) (gram_axis ak)
    obtain ⟨_,hc⟩ := m.product_exists rf pr g.ax.1 (gram_axis wk)
    exact (sample_column p g vy ak wk vk lb hc edge nk jk).mpr (sl _ _ _ _ _ _ _ vy ak wk vk lb hc)

def Secant (Q : X → X → Prop) (e f x y w v : X) :=
  ∃ h a s r j, Sample Q e f x y w v h a s r j ∧ Scale Q e f s r j

theorem secant_forces (g : Secant Q e f x y w v) : Stretch Q e f x y w v := by
  obtain ⟨_,_,_,_,_,a,b⟩ := g
  exact (sample_iff p a).mp b

#print axioms Secant

#print axioms sample_iff
#print axioms secant_forces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
