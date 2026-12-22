import OPNearPair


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


/-- Unbounded prime norms are equivalent to first returns that
    reach the double up to a growing allowance. On the reverse
    implication the prime norm may occur at a different input. -/
theorem op_near_landau (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b, rc_count Q e o b → ∃ y c n v z g G A h a i, rc_count Q e o y ∧
      CountDvd Q e o d y ∧ Smaller Q e o b y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e n ∧
      am_mul Q e o d y v ∧ OPAheadNext Q e o d y n z ∧
      rc_count Q e o g ∧ am_mul Q e o t g G ∧ am_mul Q e o t t A ∧
      IntrinsicSum Q g A h ∧ am_mul Q e o h h a ∧ Within Q e o a y ∧
      IntrinsicSum Q z G i ∧ Within Q e o v i) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  constructor
  · intro many b hb
    obtain ⟨G,hG,tb⟩ := cd_mul w ht hb
    obtain ⟨A,hA,tt⟩ := cd_mul w ht ht
    obtain ⟨h,ba⟩ := plus b A
    have hh := count_add w hb hA ba
    obtain ⟨a,ha,ww⟩ := cd_mul w hh hh
    obtain ⟨k,bk⟩ := plus b a
    obtain ⟨y,c,n,v,z,hy,ev,ky,yy,ce,dy,next,hit⟩ :=
      (op_ahead_landau w two three).mp many k (count_add w hb ha bk)
    obtain ⟨i,zg⟩ := plus z G
    have by' := op_limit_strict w hb hy ⟨a,ha,bk⟩ ky
    obtain ⟨r,hr,_,kr⟩ := ky
    obtain ⟨m,hm,_,vm⟩ := hit
    exact ⟨y,c,n,v,z,b,G,A,h,a,i,hy,ev,by',yy,ce,dy,next,hb,tb,tt,ba,ww,
      within_trans w ⟨b,hb,an_swap w bk⟩ ⟨r,hr,kr⟩,zg,within_trans w ⟨m,hm,vm⟩ ⟨G,hG,zg⟩⟩
  intro late m hm
  obtain ⟨u,hu,mm⟩ := cd_mul w hm hm
  obtain ⟨r,ue⟩ := plus u e
  obtain ⟨p,hp,dr⟩ := cd_mul w hd (rc_succ hu ue)
  obtain ⟨b,pm⟩ := plus p m
  have hb := count_add w hp hm pm
  obtain ⟨y,c,n,v,z,g,G,A,h,a,i,hy,ev,by',yy,ce,dy,next,hg,tg,tt,gt,ww,wy,zg,vi⟩ :=
    late b hb
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w by' ⟨b,hb,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  obtain ⟨j,hj⟩ := turn_exists w
  obtain ⟨s,yj⟩ := plus y j
  rcases op_dichotomy w hj hy ny yy ce yj with prime|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,no⟩
  · exact ⟨y,c,n,hy,op_limit_strict w hm hy ⟨p,hp,an_swap w pm⟩ by',yy,ce,prime⟩
  obtain ⟨q,P',hq,hP,_,yp,qp⟩ := op_ahead_split w hy ny yy ce no
  obtain ⟨D',_,dq⟩ := cd_mul w hd hq.1
  obtain ⟨x,B,hx,_,_,jx,xx,be⟩ :=
    op_near_extract w two three four hy ev yy ce next dy hg tg tt gt ww wy zg vi hq hP yp qp dq
  exact ⟨x,B,q,hx,op_near_floor w two hm mm ue dr pm by' hx xx be dq jx,xx,be,hq⟩

#print axioms op_near_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
