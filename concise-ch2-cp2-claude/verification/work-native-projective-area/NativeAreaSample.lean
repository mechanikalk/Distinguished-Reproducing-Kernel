import NativeAreaCross

/-! Draw two chart points at x and x+t v. The chord r joins the images and j=t(h w) is the proposed rescaled reading. -/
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

structure Sample (Q : X → X → Prop) (e f x y w v h a s r j : X) : Prop where
  base : NativeIncidenceDiagram.Shift Q e f x y h
  here : ¬ Origin Q h
  ax : Scale Q e f h a x
  there : ¬ Origin Q s
  chord : ∃ t d u b c, ¬ Origin Q t ∧ Scale Q e f t v d ∧ AddPoint Q e f x d u ∧
    NativeIncidenceDiagram.Shift Q e f u y s ∧ Scale Q e f s b u ∧ AddPoint Q e f a r b ∧
    Scale Q e f h w c ∧ Scale Q e f t c j

theorem sample_column {B C D L U R J : X} (g : Sample Q e f x y w v h a s r j)
    (vy : Pairing Q e f v y L) (ak : Pairing Q e f a k B) (wk : Pairing Q e f w k C)
    (vk : Pairing Q e f v k D) (lb : Times Q e f L B U) (hc : Times Q e f h C z)
    (edge : Scale Q e f s r n) (nk : Pairing Q e f n k R) (jk : Pairing Q e f j k J) :
    R=J ↔ Plus Q e f U z D := by
  obtain ⟨no,m,rf,pr⟩ := p.toPanel
  obtain ⟨t,d,u,b,c,nt,tv,xd,top,sb,ar,hw,tc⟩ := g.chord
  obtain ⟨_,xk⟩ := m.pairing_exists rf pr x k
  obtain ⟨_,dk⟩ := m.pairing_exists rf pr d k
  obtain ⟨_,uk⟩ := m.pairing_exists rf pr u k
  obtain ⟨_,bk⟩ := m.pairing_exists rf pr b k
  obtain ⟨_,ck⟩ := m.pairing_exists rf pr c k
  obtain ⟨_,rk⟩ := m.pairing_exists rf pr r k
  obtain ⟨_,dy⟩ := m.pairing_exists rf pr d y
  obtain rfl := (m.full_rays rf pr).single (m.gram_scale rf pr no hw wk ck) hc
  exact chord_column p nt (m.gram_scale rf pr no g.ax ak xk) (m.gram_scale rf pr no tv vk dk)
    (m.gram_add rf pr no xd xk dk uk) (m.gram_scale rf pr no sb bk uk)
    (m.gram_add rf pr no ar ak rk bk) (m.gram_scale rf pr no tv vy dy)
    (shift_add p g.base xd dy top) lb (m.gram_scale rf pr no tc ck jk)
    (m.gram_scale rf pr no edge rk nk)

#print axioms Sample

#print axioms sample_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
