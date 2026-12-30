import RHCutDecode

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

theorem cut_inverse (w : rw_marked Q e o f M D P) (px : ro_positive Q e o x)
    (xu : am_mul Q e o x u e) : ro_positive Q e o u := by
  obtain ⟨v,rv,nv,_,_,vx,unique,_⟩ := am_inverse w (ad_axis w xu) px.2
  exact ro_pos_transfer w ⟨ro_quot w px.1 (ro_unit w).1 px.2 vx,nv⟩ (am_rev (unique u xu))

theorem cut_term (w : rw_marked Q e o f M D P) (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (px : ro_positive Q e o x) (read : K x x c) : ∃ t, CutWeight Q e o K k j c t := by
  obtain ⟨u,ru,_,_,xu,_⟩ := am_inverse w (am_star_axis w (ro_self w px.1)) px.2
  obtain ⟨v,uv⟩ := (an_group w).reversible.onto u e
  obtain ⟨a,ra,ak,_⟩ := rpow_total w ru ck
  obtain ⟨b,_,bj,_⟩ := rpow_total w (az_diff_axis w ru am_unit uv) cj
  obtain ⟨g,ab,_⟩ := am_total w ra b
  obtain ⟨h,uu,_⟩ := am_total w ru u
  obtain ⟨t,hg,_⟩ := am_total w (am_closed w uu ru) g
  exact ⟨t,x,u,v,a,b,g,h,px,read,xu,uv,ak,bj,ab,uu,hg⟩

/-- Agreement of the raw table rows suffices, even if two readings
    give different names for every intermediate quantity. -/
theorem cut_weight_unique (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (first : CutWeight Q e o K k j c s) (last : CutWeight Q e o K k j d t)
    (cd : SameRow Q c d) : SameRow Q s t := by
  obtain ⟨x,u,v,a,b,g,h,px,xc,xu,uv,ak,bj,ab,uu,hg⟩ := first
  obtain ⟨y,U,V,A,B,G,H,py,yd,yU,UV,Ak,Bj,AB,UU,HG⟩ := last
  have same := cut_injective w kval px py xc yd cd
  have uU := (am_cancel w px.2 xu (am_move w yU (am_rev same) am_refl am_refl)).mpr am_refl
  have vV := (an_group w).cancel ((ag_rows w uU am_refl am_refl).mp uv) UV am_refl
  have gG := am_congr w ab AB (rpow_congr w ak Ak uU am_refl) (rpow_congr w bj Bj vV am_refl)
  exact am_congr w hg HG (am_congr w uu UU uU uU) gG

/-- At zero moment order, adding two to k gives the usual Dirichlet
    exponent. The weight is characterized by multiplication to one. -/
theorem cut_dirichlet (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c)
    (one : IntrinsicSum Q k e a) (two : IntrinsicSum Q a e b)
    (term : CutWeight Q e o K k o c t) :
    ∃ y, rpow_at Q e o x b y ∧ am_mul Q e o y t e := by
  obtain ⟨u,v,h,r,g,U,xu,uv,uk,vo,hr,uu,ug⟩ := cut_decode w kval px read term
  have ru := ad_axis w uu
  have re := rpow_unique w vo (rpow_zero (az_diff_axis w ru am_unit uv))
  have gh := am_congr w hr (am_one_right w (rpow_axis w uk)) am_refl re
  obtain ⟨m,uh,_⟩ := am_total w ru h
  obtain ⟨q,um,_⟩ := am_total w ru m
  have qt := am_congr w (am_compose w uu uh um) ug am_refl (am_rev gh)
  have pow := rpow_succ (rpow_succ uk one uh) two (am_move w um am_refl am_refl qt)
  obtain ⟨y,_,xy,_⟩ := rpow_total w (ad_axis w xu) (rpow_count pow)
  exact ⟨y,xy,(rpow_product w xu xy pow).mp (rpow_unit w (rpow_count pow))⟩

#print axioms cut_inverse
#print axioms cut_term
#print axioms cut_weight_unique
#print axioms cut_dirichlet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
