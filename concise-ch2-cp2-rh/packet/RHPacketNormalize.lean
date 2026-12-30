import RHPacketFactors

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C U V W : X × X}
variable {ι : Type} {α β : ι} {I : ι → Prop}
variable {H : (ι → X → Prop) → X → Prop} {Y : ι → X × X}

variable {F G J T : ι → ι → X → Prop} {R S : ι → X → Prop}

/-- Square roots and their inverses are computed in the recovered
    order. The division is confined to the positive diagonal. -/
theorem packet_inverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (one : ∀ i j a b, F i j a → F i j b → SameRow Q a b)
    (pos : ∀ i, I i → ∃ d, F i i d ∧ ro_positive Q e o d) :
    PacketVector Q e I (fun i x => ∃ p, DiagonalRoot Q e o F i p ∧ am_mul Q e o p x e) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨p,hp⟩ := diagonal_root (U:=F) (α:=i) w pin (pos i hi)
    obtain ⟨rp,np⟩ := diagonal_live w hp
    obtain ⟨x,_,_,_,px,_⟩ := am_inverse w rp np
    exact ⟨x,p,hp,px⟩
  · rintro _ _ _ ⟨_,_,px⟩
    exact ad_axis w (am_reverse w px)
  rintro _ _ _ _ ⟨p,hp,px⟩ ⟨q,hq,qy⟩
  have py := am_move w qy (diagonal_unique w one hq hp) am_refl am_refl
  exact (am_cancel w (diagonal_live w hp).2 px py).mpr am_refl

theorem packet_amplitude (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (one : ∀ i j a b, F i j a → F i j b → SameRow Q a b)
    (pos : ∀ i, I i → ∃ d, F i i d ∧ ro_positive Q e o d)
    (ps : PacketPositive Q e o I H (PacketProduct Q e o F G)) :
    PacketPositive Q e o I H (PacketProduct Q e o (Amplitude Q e o F) G) := by
  have vec := packet_inverse w pin one pos
  refine packet_map sum (packet_weight w sum ps vec) ?_
  rintro i j z hi hj ⟨r,b,⟨u,v,q,⟨p,hp,pu⟩,⟨t,ht,tv⟩,vq,uq⟩,⟨a,c,fa,gc,ac⟩,rb⟩
  have tt : am_star Q e o t t := by
    obtain ⟨_,_,pt,_⟩ := ht
    exact ro_self w pt.1
  have vv := ro_inv_fixed w tt tv (ad_axis w (am_reverse w tv))
  have uv := am_move w uq am_refl (am_star_congr w vq vv am_refl) am_refl
  obtain ⟨d,pt,_⟩ := am_total w (ad_axis w pu) t
  have dr := aq_quad w pu tv pt uv am_one_left
  obtain ⟨x,ra,_⟩ := am_total w (ad_axis w rb) a
  obtain ⟨k,dx,_⟩ := am_total w (ad_axis w dr) x
  have ak := am_assoc w dr ra am_one_left dx
  have xd := aq_comm w (am_move w dx am_refl am_refl (am_rev ak)) (am_closed w ra (ad_axis w ac))
  exact ⟨x,c,⟨p,t,d,a,hp,ht,pt,fa,xd⟩,gc,am_compose w ra ac rb⟩

theorem packet_amp_single (w : rw_marked Q e o f M D P)
    (one : ∀ i j a b, F i j a → F i j b → SameRow Q a b)
    (x : Amplitude Q e o F α β a) (y : Amplitude Q e o F α β b) :
    SameRow Q a b := by
  obtain ⟨p,q,t,c,hp,hq,pq,fc,at'⟩ := x
  obtain ⟨d,bt,fd⟩ := amplitude_product w one y hp hq pq
  have live := aq_live w pq (diagonal_live w hp).2 (diagonal_live w hq).2
  have rt := am_closed w pq (diagonal_live w hq).1
  exact (am_cancel w live (aq_comm w at' rt) (aq_comm w bt rt)).mpr (one _ _ _ _ fc fd)

#print axioms packet_inverse
#print axioms packet_amplitude
#print axioms packet_amp_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
