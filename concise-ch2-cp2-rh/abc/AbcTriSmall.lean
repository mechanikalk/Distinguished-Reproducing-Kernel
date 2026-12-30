import AbcReturnLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B C T R j m q r s u v x y z : X}

/-- If A B divides R q, removing the common factor of A and R gives a
    divisor a of q. Cancellation then assigns the complementary factor
    b to B. Both tests retain the same original multiplier R. -/
theorem abc_tri_split (w : rw_marked Q e o f M D P)
    (hA : rc_count Q e o A) (hB : rc_count Q e o B)
    (AB : am_mul Q e o A B T) (nT : ¬ SameRow Q T o)
    (hR : rc_count Q e o R) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (Rq : am_mul Q e o R q m) (Tm : CountDvd Q e o T m) :
    ∃ a b g h, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
      rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ am_mul Q e o a b q ∧
      am_mul Q e o R a g ∧ CountDvd Q e o A g ∧
      am_mul Q e o R b h ∧ CountDvd Q e o B h := by
  have nA : ¬ SameRow Q A o := fun ao => nT ((am_zero w AB).mpr (.inl ao))
  obtain ⟨d,a,l,gcd,_,ha,na,hl,da,dl,_,test,_⟩ := abc_residual_data w hA nA hR
  obtain ⟨b,hb,ab⟩ := (test q m hq Rq).mp (cd_trans w ⟨B,hB,AB⟩ Tm)
  have nb : ¬ SameRow Q b o := fun bo => nq ((am_zero w ab).mpr (.inr bo))
  obtain ⟨g,_,Ra⟩ := cd_mul w hR ha
  obtain ⟨h,_,Rb⟩ := cd_mul w hR hb
  obtain ⟨p,_,lb⟩ := cd_mul w hl hb
  have Bp := abc_dvd_cancel w nA AB (aq_quad w dl ab da lb Rq) Tm hB
  have lR : CountDvd Q e o l R := ⟨d,gcd.1,aq_comm w dl (cd_axis w hl)⟩
  exact ⟨a,b,g,h,ha,na,hb,nb,ab,Ra,(test a g ha Ra).mpr (cd_self w ha),Rb,
    cd_trans w Bp (abc_dvd_product w lR (cd_self w hb) lb Rb)⟩

/-- The three residual factors multiply to q. After scaling each by j,
    their product is strictly below the cube of s, so one scaled factor
    suffices within s. Restoring R covers its original factor. -/
theorem abc_tri_small (w : rw_marked Q e o f M D P)
    (hA : rc_count Q e o A) (hB : rc_count Q e o B) (hC : rc_count Q e o C)
    (AB : am_mul Q e o A B T) (TC : am_mul Q e o T C r) (nr : ¬ SameRow Q r o)
    (hR : rc_count Q e o R) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (Rq : am_mul Q e o R q m) (rm : CountDvd Q e o r m)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (jj : am_mul Q e o j j x) (xj : am_mul Q e o x j y) (yq : am_mul Q e o y q v)
    (hs : rc_count Q e o s) (ss : am_mul Q e o s s z) (zs : am_mul Q e o z s u)
    (vu : Smaller Q e o v u) :
    ∃ i t, rc_count Q e o i ∧ (¬ SameRow Q i o) ∧ Within Q e o i s ∧
      CountDvd Q e o j i ∧ am_mul Q e o R i t ∧
      (CountDvd Q e o A t ∨ CountDvd Q e o B t ∨ CountDvd Q e o C t) := by
  have hT := count_mul w hA hB AB
  have nT : ¬ SameRow Q T o := fun to' => nr ((am_zero w TC).mpr (.inl to'))
  obtain ⟨d,c,g,h,hd,nd,hc,nc,dc,Rd,Tg,Rc,Ch⟩ := abc_tri_split w hT hC TC nr hR hq nq Rq rm
  obtain ⟨a,b,l,p,ha,na,hb,nb,ab,Ra,Al,Rb,Bp⟩ := abc_tri_split w hA hB AB nT hR hd nd Rd Tg
  obtain ⟨I,hI,ja⟩ := cd_mul w hj ha
  obtain ⟨J,hJ,jb⟩ := cd_mul w hj hb
  obtain ⟨K,hK,jc⟩ := cd_mul w hj hc
  have restore {a i g A : X} (ha : rc_count Q e o a) (hi : rc_count Q e o i)
      (ja : am_mul Q e o j a i) (Ra : am_mul Q e o R a g) (Ag : CountDvd Q e o A g) :
      ∃ t, am_mul Q e o R i t ∧ CountDvd Q e o A t := by
    obtain ⟨t,_,Ri⟩ := cd_mul w hR hi
    have ai : CountDvd Q e o a i := ⟨j,hj,aq_comm w ja (cd_axis w ha)⟩
    exact ⟨t,Ri,cd_trans w Ag (abc_dvd_product w (cd_self w hR) ai Ra Ri)⟩
  rcases abc_order w hI hs with Is|⟨L,hL,_,sL⟩
  · obtain ⟨t,RI,At⟩ := restore ha hI ja Ra Al
    exact ⟨I,t,hI,aq_live w ja nj na,Is,⟨a,ha,ja⟩,RI,.inl At⟩
  rcases abc_order w hJ hs with Js|⟨H,hH,_,sH⟩
  · obtain ⟨t,RJ,Bt⟩ := restore hb hJ jb Rb Bp
    exact ⟨J,t,hJ,aq_live w jb nj nb,Js,⟨b,hb,jb⟩,RJ,.inr (.inl Bt)⟩
  rcases abc_order w hK hs with Ks|⟨N,hN,_,sN⟩
  · obtain ⟨t,RK,Ct⟩ := restore hc hK jc Rc Ch
    exact ⟨K,t,hK,aq_live w jc nj nc,Ks,⟨c,hc,jc⟩,RK,.inr (.inr Ct)⟩
  obtain ⟨W,_,xd⟩ := cd_mul w (count_mul w hj hj jj) hd
  have IJ := aq_quad w jj ab ja jb xd
  have WK := aq_quad w xj dc xd jc yq
  have zW := abc_mul_mono w hs hJ ⟨L,hL,sL⟩ ⟨H,hH,sH⟩ ss IJ
  exact (read_no_back w vu (abc_mul_mono w (count_mul w hs hs ss) hK zW ⟨N,hN,sN⟩ zs WK)).elim

#print axioms abc_tri_split
#print axioms abc_tri_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
