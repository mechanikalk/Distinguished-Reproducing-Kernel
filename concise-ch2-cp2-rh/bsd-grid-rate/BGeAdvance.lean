import BGePair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Advance both readings through a fresh prime using exactly the
    same local column. Only the extra pass contributes p and p-1. -/
theorem bge_advance (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t q)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p) (dm : am_mul Q e o d m n)
    (miss : ¬ CountDvd Q e o p t) (pair : BGePair Q e o t m G) :
    BGePair Q e o q n G := by
  obtain ⟨a,b,v,u,ha,na,hb,nb,ta,mb,first,next⟩ := pair
  have hv := count_mul w ht ha ta
  have hu := count_mul w hm hb mb
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨x,y,r,s,px,dy,ax,by',masked,keep⟩ :=
    bge_fresh w hA hB mask path hp ht pt miss hd de ha hb first
  obtain ⟨X₁,Y₁,R₁,S₁,pX,dY,vX,uY,masked',keep'⟩ :=
    bge_fresh w hA hB mask (bo_more path ij) hp ht pt miss hd de hv hu next
  have hx := bmo_count w hp.1 px
  have hy := bmo_count w hd dy
  have qr := bge_pair w ha ht hp.1 hx ta pt (bge_power w hp.1 ij px pX) ax vX
  have ns := bge_pair w hb hm hd hy mb dm (bge_power w hd ij dy dY) by' uY
  have hr := count_mul w ha hx ax
  have hs := count_mul w hb hy by'
  have nd := fun eq => hp.2.2.1 (am_rev ((rc_add_zero w eq).mp (an_swap w de)))
  have nr := aq_live w ax na (bmo_live w hp.2.1 px)
  have ns' := aq_live w by' nb (bmo_live w nd dy)
  rcases cd_decide w hp.1 ((bu_mask w hA hB).2 h mask).1 with ph|ph
  · exact ⟨r,s,R₁,S₁,hr,nr,hs,ns',qr,ns,masked ph,masked' ph⟩
  obtain ⟨N,cnt,hN,_⟩ := bu_count w hA hB hp
  have nN : ¬ SameRow Q N o := by
    obtain ⟨_,_,_,_,read,le⟩ := cnt
    exact roc_live w (count_read_counts w read).2.1 le
  obtain ⟨l,hl,rp⟩ := cd_mul w hr hp.1
  obtain ⟨k,hk,Ns⟩ := cd_mul w hN hs
  obtain ⟨l',_,Rp⟩ := cd_mul w (count_mul w hv (bmo_count w hp.1 pX) vX) hp.1
  obtain ⟨k',_,NS⟩ := cd_mul w hN (count_mul w hu (bmo_count w hd dY) uY)
  exact ⟨l,k,l',k',hl,aq_live w rp nr hp.2.1,hk,aq_live w Ns nN ns',
    bhc_assoc w qr rp Rp,packet_commute w Ns ns NS,
    keep ph N l k hN cnt rp Ns,keep' ph N l' k' hN cnt Rp NS⟩

#print axioms bge_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
