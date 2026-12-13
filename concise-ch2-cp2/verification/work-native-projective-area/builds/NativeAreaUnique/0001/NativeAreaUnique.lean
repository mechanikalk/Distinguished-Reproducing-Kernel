import NativeAreaStretch

/-! Only row equivalence is needed to turn the equation back into the explicit construction. -/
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

theorem slope_single (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (ax : Scale Q e f h a x) (left : Slope Q e f y h a w v) (right : Slope Q e f y h a w u) :
    SameRow Q v u := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,wy⟩ := m.pairing_exists r s w y
  obtain ⟨_,hk⟩ := m.product_exists r s ax.1 (gram_axis wy)
  obtain ⟨_,vy⟩ := m.pairing_exists r s v y
  obtain ⟨_,uy⟩ := m.pairing_exists r s u y
  obtain rfl := (m.full_rays r s).single (slope_pair p base ax left vy wy hk)
    (slope_pair p base ax right uy wy hk)
  apply probe_row p
  intro j _ _ vj uj
  obtain ⟨_,wj⟩ := m.pairing_exists r s w j
  obtain ⟨_,aj⟩ := m.pairing_exists r s a j
  obtain ⟨_,la⟩ := m.product_exists r s (gram_axis vy) (gram_axis aj)
  obtain ⟨_,hw⟩ := m.product_exists r s ax.1 (gram_axis wj)
  exact m.single ho (left _ _ _ _ _ _ _ vy aj wj vj la hw) (right _ _ _ _ _ _ _ uy aj wj uj la hw)

theorem slope_iff (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (ax : Scale Q e f h a x) : Slope Q e f y h a w v ↔ Stretch Q e f x y w v := by
  refine ⟨?_,stretch_slope p base ax⟩
  intro test
  obtain ⟨_,st⟩ := stretch_exists p x y w
  have same := slope_single p base ax (stretch_slope p base ax st) test
  obtain ⟨_,wy,_,tx,_,add,_,sh,hv⟩ := st
  exact ⟨_,wy,_,tx,_,add,_,sh,scale_replace p hv same⟩

#print axioms slope_single
#print axioms slope_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
