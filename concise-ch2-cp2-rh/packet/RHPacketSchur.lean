import RHPacketQuadratic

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

def PacketOuter (Q : X → X → Prop) (e o : X) {ι : Type}
    (S : ι → X → Prop) (i j : ι) (t : X) :=
  ∃ u v q, S i u ∧ S j v ∧ am_star Q e o v q ∧ am_mul Q e o u q t

/-- Entrywise multiplication, with no sum over a middle label. -/
def PacketProduct (Q : X → X → Prop) (e o : X) {ι : Type}
    (G F : ι → ι → X → Prop) (i j : ι) (t : X) :=
  ∃ a b, G i j a ∧ F i j b ∧ am_mul Q e o a b t

theorem packet_map (sum : IndexSum Q o I H) (pos : PacketPositive Q e o I H F)
    (move : ∀ i j b, I i → I j → F i j b → G i j b) : PacketPositive Q e o I H G := by
  intro R c
  obtain ⟨t,h,pt⟩ := pos R c
  unfold PacketQuadratic at *
  refine ⟨t,index_map sum h ?_,pt⟩
  intro i _ hi row
  refine index_map sum row ?_
  rintro j _ hj ⟨x,y,p,a,b,hx,hy,yp,xp,f,ab⟩
  exact ⟨x,y,p,a,b,hx,hy,yp,xp,move _ _ _ hi hj f,ab⟩

/-- Multiplying by a single outer product absorbs the feature
    into the coefficients. No choice of a function of values is used. -/
theorem packet_weight (w : rw_marked Q e o f M D P)
    (sum : IndexSum Q o I H) (pos : PacketPositive Q e o I H F) (g : PacketVector Q e I S) :
    PacketPositive Q e o I H (PacketProduct Q e o (PacketOuter Q e o S) F) := by
  intro R c
  let V (i : ι) (t : X) := ∃ x u, R i x ∧ S i u ∧ am_mul Q e o x u t
  have v : PacketVector Q e I V := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨x,hx⟩ := c.1 i hi
      obtain ⟨u,hu⟩ := g.1 i hi
      obtain ⟨t,xu,_⟩ := am_total w (c.2.1 i x hi hx) u
      exact ⟨t,x,u,hx,hu,xu⟩
    · rintro i t hi ⟨_,u,_,hu,xu⟩
      exact am_closed w xu (g.2.1 i u hi hu)
    rintro i _ _ hi ⟨_,_,x,u,p⟩ ⟨_,_,y,v,q⟩
    exact am_congr w p q (c.2.2 i _ _ hi x y) (g.2.2 i _ _ hi u v)
  obtain ⟨t,h,pt⟩ := pos V v
  unfold PacketQuadratic at *
  refine ⟨t,index_map sum h ?_,pt⟩
  intro i _ hi row
  refine index_map sum row ?_
  rintro j z hj ⟨l,m,n,k,b,⟨x,u,hx,hu,xu⟩,⟨y,v,hy,hv,yv⟩,mn,ln,hb,kb⟩
  obtain ⟨p,rp,yp,_⟩ := am_star_total w (c.2.1 j y hj hy)
  obtain ⟨q,rq,vq,_⟩ := am_star_total w (g.2.1 j v hj hv)
  obtain ⟨s,pq,_⟩ := am_total w rp q
  have sn := am_star_congr w (ac_star_product w yp vq yv pq) mn am_refl
  obtain ⟨a,xp,_⟩ := am_total w (ad_axis w xu) p
  obtain ⟨d,uq,_⟩ := am_total w (g.2.1 i u hi hu) q
  have ad := aq_quad w xu (am_move w pq am_refl am_refl sn) xp uq ln
  obtain ⟨r,db,_⟩ := am_total w (am_closed w uq rq) b
  obtain ⟨s',ar,_⟩ := am_total w (am_closed w xp rp) r
  exact ⟨x,y,p,a,r,hx,hy,yp,xp,⟨d,b,⟨u,v,q,hu,hv,vq,uq⟩,hb,db⟩,
    am_move w ar am_refl am_refl (am_rev (am_assoc w ad db kb ar))⟩

theorem packet_distribute (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (one : ∀ i j a b, I i → I j → F i j a → F i j b → SameRow Q a b)
    (axis : ∀ i j a, I i → I j → F i j a → Aligned Q e a)
    (p : PacketPositive Q e o I H (PacketProduct Q e o G F))
    (q : PacketPositive Q e o I H (PacketProduct Q e o J F))
    (add : ∀ i j a b t, I i → I j → G i j a → J i j b → IntrinsicSum Q a b t → T i j t) :
    PacketPositive Q e o I H (PacketProduct Q e o T F) := by
  refine packet_add w pin sum p q ?_
  rintro i j _ _ t hi hj ⟨a,c,ga,fc,ac⟩ ⟨b,d,jb,fd,bd⟩ plus
  have rc := axis i j c hi hj fc
  have ca := aq_comm w ac rc
  have cb := aq_comm w (am_move w bd am_refl (one i j d c hi hj fd fc) am_refl) rc
  obtain ⟨u,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨v,cv,_⟩ := am_total w rc u
  have vt := (an_group w).single (ag_distrib w ab ca cb cv) plus
  have uc := aq_comm w cv (an_sum_axis w (ad_axis w ac) (ad_axis w bd) ab)
  exact ⟨u,c,add i j _ _ _ hi hj ga jb ab,fc,am_move w uc am_refl am_refl vt⟩

#print axioms PacketOuter
#print axioms PacketProduct
#print axioms packet_map
#print axioms packet_weight
#print axioms packet_distribute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
