import NativeAreaBase

/-! The chart domain is the complement of the observed edge. Grid representatives need never be identified by equality. -/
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

theorem shift_eq (g : NativeIncidenceDiagram.Shift Q e f x y h)
    (k : NativeIncidenceDiagram.Shift Q e f x y s) : h=s :=
  p.moves.form_unique p.reflection p.projection (s:=true) g k

theorem shift_zero (g : NativeIncidenceDiagram.Shift Q e f x y h) :
    Origin Q h ↔ Q x y := by
  obtain ⟨_,a,b⟩ := g
  exact Iff.trans ⟨fun hz => ⟨_,hz,b⟩,
    fun ⟨_,hz,c⟩ => (p.moves.single hz b c).symm ▸ hz⟩ (p.toPanel.edge a).symm

theorem regular_iff (x y : X) : Regular Q e f x y ↔ ¬ Q x y := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,a⟩ := m.signed_exists r s true x y
  exact ⟨fun ⟨_,g,n⟩ edge => n ((shift_zero p g).mpr edge),
    fun ne => ⟨_,a,fun hz => ne ((shift_zero p a).mp hz)⟩⟩

theorem chart_total (g : NativeIncidenceDiagram.Shift Q e f x y h) (nh : ¬ Origin Q h) :
    ∃ a, Scale Q e f h a x := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,_,gx⟩ := m.grid.cover x
  obtain ⟨_,u⟩ := g
  obtain ⟨_,rt,ht,_⟩ := m.divide s u.2.1 nh gx.1
  obtain ⟨_,rv,hv,_⟩ := m.divide s u.2.1 nh gx.2.1
  obtain ⟨_,ga⟩ := m.make _ _ rt rv
  exact ⟨_,u.2.1,_,_,_,_,ga,ht,hv,gx⟩

theorem chart_domain (x y : X) : (∃ a, ChartAt Q e f x y a) ↔ ¬ Q x y := by
  apply Iff.trans _ (regular_iff p x y)
  constructor
  · rintro ⟨_,_,g,n,_⟩
    exact ⟨_,g,n⟩
  · rintro ⟨_,g,n⟩
    obtain ⟨_,a⟩ := chart_total p g n
    exact ⟨_,_,g,n,a⟩

theorem scale_replace (a : Scale Q e f t x y) (g : SameRow Q y z) : Scale Q e f t x z := by
  obtain ⟨rt,_,_,_,_,gx,b,c,gy⟩ := a
  obtain ⟨_,_,gz⟩ := p.moves.grid.cover z
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.movements gy gz g
  exact ⟨rt,_,_,_,_,gx,b,c,gz⟩

theorem probe_row (test : ∀ k a b, Pairing Q e f x k a → Pairing Q e f y k b → a=b) :
    SameRow Q x y := by
  intro k
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,a⟩ := m.pairing_exists r s x k
  obtain ⟨_,b⟩ := m.pairing_exists r s y k
  obtain rfl := test k _ _ a b
  exact (p.toPanel.edge a).trans (p.toPanel.edge b).symm

#print axioms shift_eq
#print axioms shift_zero
#print axioms regular_iff
#print axioms chart_total
#print axioms chart_domain
#print axioms scale_replace
#print axioms probe_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
