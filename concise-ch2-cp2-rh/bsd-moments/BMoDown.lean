import BMoSide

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

/-- If one sign has any fixed power saving, the next test forces
    the original test, including the other sign at every late input. -/
theorem bmo_down (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (far : BMoFar Q e o F) (side : BMoSide Q e o F) : BOThin Q e o F := by
  intro m hm nm
  have grp := an_group w
  obtain ⟨k,c,d,L,K,B,km,hk,hc,hd,hL,lk,sum,bound⟩ := bmo_side w side hm
  obtain ⟨j,kj⟩ := grp.reversible.onto k o
  have jm : SameRow Q j m ∨ IntrinsicSum Q j m o := by
    rcases km with eq|neg
    · exact .inr (an_swap w ((ag_rows w eq am_refl am_refl).mp kj))
    exact .inl (grp.cancel kj neg am_refl)
  have hj : Whole Q e o j := by
    rcases jm with eq|neg
    · exact .inl (count_move w hm (am_rev eq))
    exact .inr ⟨m,hm,an_swap w neg⟩
  obtain ⟨b,hb,force⟩ := far L K B hL lk sum m c e d hm nm hc (count_one w) hd
  obtain ⟨q,hq,both⟩ := bb_middle_after w hc hd
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hq
  refine ⟨l,hl,?_⟩
  intro n u y s hn nz ln read mu nn
  obtain ⟨bn,qn,_⟩ := after n ln
  obtain ⟨cn,dn,_⟩ := both n qn
  obtain ⟨x,ku,_⟩ := am_total w (am_star_axis w (whole_real w hk)) u
  obtain ⟨z,ju,_⟩ := am_total w (am_star_axis w (whole_real w hj)) u
  obtain ⟨p,np,hp⟩ := bmo_pow w hn (count_add w hL (rc_succ hL lk) sum)
  obtain ⟨t,_,cp⟩ := cd_mul w hc hp
  obtain ⟨g,_,ng⟩ := cd_mul w hn hp
  obtain ⟨a,v,ha,xa,av,vt⟩ := bound n u x p t hn nz dn read ku np cp
  have tg := be_mono w hp cn (aq_comm w cp (cd_axis w hp)) (aq_comm w ng (cd_axis w hp))
  have xs := within_trans w xa (bmo_order w ha (count_mul w hn hn nn) hL lk av
    (bmo_square w hL lk sum hn nn np ng) (within_trans w vt tg))
  have hu := bo_signed w (bo_sum_data w data) read
  rcases bds_bound w (whole_mul w hj hu ju) (count_mul w hn hn nn) with large|zs
  · obtain ⟨i,_,v',a',u',p',t',hi,ni,⟨r,hr,_,dr⟩,_,_,old,kv,ha',au,ip,ct,high⟩ :=
      force n u s j k z hn nz bn read nn jm (an_swap w kj) ju large
    obtain ⟨b',y',hb',le,by',yt⟩ := bound i v' a' p' t' hi ni ⟨r,hr,dr⟩ old kv ip ct
    exact (read_no_back w high (within_trans w (bmo_mono w ha' hb' le au by') yt)).elim
  have xz := ad_right w grp kj ku ju am_zero_left
  have box := bds_box w (whole_mul w hk hu ku) xz xs zs
  rcases km with eq|neg
  · exact bo_box w (am_congr w ku mu eq am_refl) box
  exact be_neg w (ad_right w grp neg ku mu am_zero_left) box

#print axioms bmo_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
