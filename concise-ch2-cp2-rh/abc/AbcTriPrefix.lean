import AbcTriTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k m n r s K L : X}

/-- A different name for the square height must agree also in the
    triple product and in the norm reading for every turn. -/
theorem abc_tri_lift_move (w : rw_marked Q e o f M D P)
    (lift : AbcRightLift Q e o d a b c n r i j K m s) (eq : SameRow Q K L) :
    AbcRightLift Q e o d a b c n r i j L m s := by
  obtain ⟨l,x,y,z,u,v,t,R,S,h,q,g,al,bl,ac,dt,aa,cc,uv,legs,out,turn,rest⟩ := lift
  obtain ⟨hx,hy,hz,xx,yy,zz⟩ := legs
  obtain ⟨hi,hj,ni,nj,cop,sum,⟨p,ij,pK⟩,rad⟩ := out
  refine ⟨l,x,y,z,u,v,t,R,S,h,q,g,al,bl,ac,dt,aa,cc,uv,
    ⟨hx,hy,hz,xx,yy,am_move w zz am_refl am_refl eq⟩,
    ⟨hi,hj,ni,nj,cop,(ag_rows w am_refl am_refl eq).mp sum,
      ⟨p,ij,am_move w pK am_refl eq am_refl⟩,rad⟩,?_,rest⟩
  intro I hI
  obtain ⟨U,V,G,H,Ia,cU,Iy,xV,hG,hH,GG,Gz,W,star,HW⟩ := turn I hI
  exact ⟨U,V,G,H,Ia,cU,Iy,xV,hG,hH,GG,Gz,W,star,am_move w HW am_refl am_refl eq⟩

theorem abc_tri_move (w : rw_marked Q e o f M D P)
    (pick : AbcTriPick Q e o k K) (eq : SameRow Q K L) : AbcTriPick Q e o k L := by
  obtain ⟨s,l,x,y,⟨a,b,c,n,r,d,i,j,m,point,two,odd,lift⟩,kl,Kk,sl,yx⟩ := pick
  exact ⟨s,l,x,y,⟨a,b,c,n,r,d,i,j,m,point,two,odd,abc_tri_lift_move w lift eq⟩,
    kl,rpow_move w Kk eq am_refl am_refl,sl,yx⟩

/-- Both input rows lie strictly below the output. The sum c is at
    most its square, which lies within z, which lies within K. -/
theorem abc_tri_below (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (lift : AbcRightLift Q e o d a b c n r i j K m s) :
    Smaller Q e o a K ∧ Smaller Q e o b K := by
  obtain ⟨_,_,_,z,u,v,_,_,_,_,_,_,_,_,_,_,aa,cc,uv,⟨_,_,hz,_,_,zz⟩,out,_⟩ := lift
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨hK,nK,_⟩ := abc_positive w out
  have cv := divisor_within w hc (aq_live w cc nc nc) ⟨c,hc,cc⟩
  have vz : Within Q e o v z := ⟨u,count_mul w point.1 point.1 aa,an_swap w uv⟩
  have cK := within_trans w cv (within_trans w vz (divisor_within w hz nK ⟨z,hz,zz⟩))
  have ac : Smaller Q e o a c := ⟨b,point.2.1,point.2.2.2.1,point.2.2.2.2.2.1⟩
  have bc : Smaller Q e o b c := ⟨a,point.1,point.2.2.1,an_swap w point.2.2.2.2.2.1⟩
  exact ⟨(abc_order w hK point.1).resolve_left (fun Ka => read_no_back w ac (within_trans w cK Ka)),
    (abc_order w hK point.2.1).resolve_left (fun Kb => read_no_back w bc (within_trans w cK Kb))⟩

/-- Scan both input rows. For a positive coprime pair with odd second
    entry, a single lift tests all representatives of those rows. -/
theorem abc_tri_decide (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hK : rc_count Q e o K) :
    AbcTriPick Q e o k K ∨ ¬ AbcTriPick Q e o k K := by
  let T := fun a b => ∃ A B c n r d i j m s l x y,
    SameRow Q a A ∧ SameRow Q b B ∧ AbcPoint Q e o A B c n r ∧
    IntrinsicSum Q e e d ∧ (¬ CountDvd Q e o d B) ∧ AbcRightLift Q e o d A B c n r i j K m s ∧
    IntrinsicSum Q k e l ∧ rpow_at Q e o K k x ∧ rpow_at Q e o s l y ∧ Smaller Q e o y x
  have move : ∀ a b p q, SameRow Q a p → SameRow Q b q → T a b → T p q := by
    rintro a b p q ap bq ⟨A,B,c,n,r,d,i,j,m,s,l,x,y,aA,bB,rest⟩
    exact ⟨A,B,c,n,r,d,i,j,m,s,l,x,y,am_trans (am_rev ap) aA,am_trans (am_rev bq) bB,rest⟩
  have test : ∀ a b, rc_count Q e o a → rc_count Q e o b → T a b ∨ ¬ T a b := by
    intro a b ha hb
    rcases hs_row_cases w a o with ao|na
    · right
      rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,aA,_,point,_⟩
      exact point.2.2.1 (am_trans (am_rev aA) ao)
    rcases hs_row_cases w b o with bo|nb
    · right
      rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,bB,point,_⟩
      exact point.2.2.2.1 (am_trans (am_rev bB) bo)
    obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
    rcases cd_decide w (rc_succ (count_one w) two) hb with db|odd
    · right
      rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,bB,_,two',miss,_⟩
      exact miss (cd_move w db ((an_group w).single two two') bB)
    obtain ⟨g,gcd⟩ := count_gcd w ha hb
    rcases hs_row_cases w g e with ge|ne
    · have cop : CountCoprime Q e o a b := by
        intro h hh hA hB
        obtain ⟨u,hu,hu'⟩ := count_greatest w gcd hh hA hB
        exact (factor_one w hh hu (am_move w hu' am_refl am_refl ge)).1
      obtain ⟨c,n,r,point⟩ := abc_point_exists w ha hb na nb cop
      obtain ⟨i,j,L,m,s,lift⟩ := abc_right_lift w point two odd
      have out : AbcPoint Q e o i j L m s := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := lift
        exact out
      obtain ⟨x,y,_,⟨Lk,⟨l,kl,sl⟩,_⟩,hx,hy,_⟩ :=
        abc_reading_exists w out hk (count_one w) (am_one_live w)
      have force : T a b → SameRow Q L K ∧ Smaller Q e o y x := by
        rintro ⟨A,B,C,N,R,D',I,J,M',S,H,U,V,aA,bB,other,two',_,lift',kH,Kk,SH,VU⟩
        have cC := (abc_point_unique w point other aA bB).1
        obtain ⟨_,_,LK,_,sS⟩ := abc_lift_unique w lift lift'
          ((an_group w).single two two') aA bB cC
        have xU := rpow_congr w Lk Kk LK am_refl
        have yV := rpow_congr w sl SH sS ((an_group w).single kl kH)
        obtain ⟨t,ht,nt,Vt⟩ := VU
        exact ⟨LK,t,ht,nt,(ag_rows w yV am_refl xU).mpr Vt⟩
      rcases hs_row_cases w L K with LK|diff
      · rcases abc_order w hx hy with xy|yx
        · exact .inr (fun hit => read_no_back w (force hit).2 xy)
        exact .inl ⟨a,b,c,n,r,d,i,j,m,s,l,x,y,am_refl,am_refl,point,two,odd,
          abc_tri_lift_move w lift LK,kl,rpow_move w Lk LK am_refl am_refl,sl,yx⟩
      exact .inr (fun hit => diff (force hit).1)
    right
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,aA,bB,point,_⟩
    exact ne (point.2.2.2.2.1 g gcd.1 (cd_move w gcd.2.1 am_refl aA)
      (cd_move w gcd.2.2.1 am_refl bB))
  let hit := fun a => ∃ b, rc_count Q e o b ∧ Smaller Q e o b K ∧ T a b
  have check : ∀ a, rc_count Q e o a → hit a ∨ ¬ hit a := by
    intro a ha
    rcases abc_quiet_scan w (T a) (fun b => test a b ha)
      (fun b q _ _ bq => move a b a q am_refl bq) hK with yes|no
    · exact .inl yes
    exact .inr (fun ⟨b,hb,bK,t⟩ => no b hb bK t)
  have carry : ∀ a p, rc_count Q e o a → rc_count Q e o p → SameRow Q a p → hit a → hit p := by
    rintro a p _ _ ap ⟨b,hb,bK,t⟩
    exact ⟨b,hb,bK,move a b p b ap am_refl t⟩
  rcases abc_quiet_scan w hit check carry hK with yes|no
  · obtain ⟨_,_,_,_,_,_,A,B,c,n,r,d,i,j,m,s,l,x,y,_,_,point,two,odd,lift,kl,Kk,sl,yx⟩ := yes
    exact .inl ⟨s,l,x,y,⟨A,B,c,n,r,d,i,j,m,point,two,odd,lift⟩,kl,Kk,sl,yx⟩
  right
  rintro ⟨s,l,x,y,⟨a,b,c,n,r,d,i,j,m,point,two,odd,lift⟩,kl,Kk,sl,yx⟩
  obtain ⟨aK,bK⟩ := abc_tri_below w point lift
  exact no a point.1 aK ⟨b,point.2.1,bK,a,b,c,n,r,d,i,j,m,s,l,x,y,
    am_refl,am_refl,point,two,odd,lift,kl,Kk,sl,yx⟩

#print axioms abc_tri_lift_move
#print axioms abc_tri_move
#print axioms abc_tri_below
#print axioms abc_tri_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
