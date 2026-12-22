import AbcTriScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A : X}

/-- Choose all exponents before the cutoff and the support. The
    strict gap 3t between the two exponents pays for rounding Y. -/
theorem abc_tri_cube (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hA : rc_count Q e o A) (nA : ¬ SameRow Q A o) :
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y → ∃ V, AbcTriScale Q e o k t A Y V := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨E,two⟩ := plus e e
  obtain ⟨F,four⟩ := plus E E
  obtain ⟨m,Ft⟩ := plus F t
  have hE := rc_succ he two
  have hF := count_add w hE hE four
  have hm := count_add w hF ht Ft
  obtain ⟨l,kl⟩ := plus k e
  have hl := rc_succ hk kl
  obtain ⟨g,hg,mk⟩ := cd_mul w hm hk
  obtain ⟨n,hn,ml⟩ := cd_mul w hm hl
  have gm := ag_distrib w kl mk (am_one_right w (cd_axis w hm)) ml
  obtain ⟨a,gF⟩ := plus g F
  have ha := count_add w hg hF gF
  have atn := an_swap w (az_rotate w (an_swap w Ft) (an_swap w gF) (an_swap w gm))
  obtain ⟨d,nn⟩ := plus n n
  obtain ⟨h,dn⟩ := plus d n
  have hd := count_add w hn hn nn
  have hh := count_add w hd hn dn
  obtain ⟨b,aa⟩ := plus a a
  obtain ⟨p,ba⟩ := plus b a
  have hb := count_add w ha ha aa
  have hp := count_add w hb ha ba
  obtain ⟨i,tt⟩ := plus t t
  obtain ⟨j,it⟩ := plus i t
  have hi := count_add w ht ht tt
  have hj := count_add w hi ht it
  have nj := abc_add_live w hi ht (abc_add_live w ht ht nt tt) it
  have bi := raq_medial w atn atn aa tt nn
  have pj := raq_medial w bi atn ba it dn
  have nh := abc_add_live w hj hp nj (an_swap w pj)
  obtain ⟨J,AJ⟩ := plus A e
  obtain ⟨u,hu,hJ⟩ := cd_mul w hh (rc_succ hA AJ)
  obtain ⟨T,hT,nT,all⟩ := abc_quiet_width w hu
  obtain ⟨G,hG,_,room⟩ := abc_ceiling_room w two hF hh hp ⟨j,hj,nj,pj⟩ e he
  obtain ⟨Z,TG⟩ := plus T G
  refine ⟨Z,count_add w hT hG TG,abc_add_live w hT hG nT TG,?_⟩
  intro Y hY ZY
  have GY := abc_smooth_above w hG hY ⟨T,hT,an_swap w TG⟩ ZY
  have TY := abc_smooth_above w hT hY ⟨G,hG,TG⟩ ZY
  obtain ⟨B,H,x,q,hB,EB,FB,Bh,YH,Bp,hx,_,ex,qY⟩ := room Y hY GY
  have nB := abc_digits_base_live w (abc_slot_split w hB he he two EB).1
  have hH := abc_power_count w hB Bh
  have nH := abc_power_live w hB nB Bh
  obtain ⟨V,Ba,hV,nV,_⟩ := abc_power w hB nB ha
  obtain ⟨y,_,VV⟩ := cd_mul w hV hV
  have yV := (rpow_add_iff w (rpow_add w Ba Ba aa VV) Ba ba).mp Bp
  refine ⟨V,hV,nV,⟨y,x,VV,yV,smaller_cancel w hx hY he ex am_one_left qY⟩,
    ⟨E,F,m,g,a,l,n,d,h,B,H,two,four,Ft,mk,gF,kl,ml,nn,dn,hB,FB,Ba,Bh,YH⟩,?_⟩
  obtain ⟨s,Bg,hs,_⟩ := abc_power w hB nB hg
  have gh := within_trans w (show Within Q e o g n from ⟨m,hm,gm⟩)
    (show Within Q e o n h from ⟨d,hd,an_swap w dn⟩)
  have sH := abc_index_power w hB nB gh Bg Bh
  obtain ⟨z,r,v,ss,zs,rl,Hk⟩ := abc_tri_powers w hB nB hm hk hl mk ml nn dn Bg Bh
  obtain ⟨C,D',W,P',U,BB,CC,DC,WB,Ps,hU,_,UV⟩ := abc_tri_cost w two four hB FB Bg gF Ba
  obtain ⟨L,HH⟩ := plus H H
  intro R c hR nR YA Rc
  refine abc_tri_count w kl hR hH nH HH YH hs sH ss zs rl Hk hB nB BB CC DC WB Ps hU UV ?_
  intro i t hi ni iH Ri
  exact abc_tri_width w two hA nA AJ hJ hB EB hh nh Bh hY YH HH hT TY all hR nR YA Rc hi ni iH Ri

#print axioms abc_tri_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
