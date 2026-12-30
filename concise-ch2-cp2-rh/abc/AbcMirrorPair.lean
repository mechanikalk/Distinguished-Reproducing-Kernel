import AbcTriLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d i j x z K : X}

/-- With the smaller parameter first, the odd gap gives the original
    positive sum. Its lift has the prescribed norm and square height. -/
theorem abc_mirror_ordered (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (cop : CountCoprime Q e o a b)
    (hx : rc_count Q e o x) (ax : IntrinsicSum Q a x b) (odd : ¬ CountDvd Q e o d x)
    (aa : am_mul Q e o a a i) (bb : am_mul Q e o b b j)
    (ij : IntrinsicSum Q i j z) (zz : am_mul Q e o z z K) :
    ∃ y A B m s u t, rc_count Q e o y ∧ IntrinsicSum Q a b y ∧
      am_mul Q e o x y u ∧ am_mul Q e o a b t ∧ AbcTriHeight Q e o K s ∧
      AbcPoint Q e o A B K m s ∧
      (∃ v, am_mul Q e o d t v ∧ AbcLegs Q e o A B K u v z) := by
  have nx : ¬ SameRow Q x o := fun xo => odd (cd_zero w (rc_succ (count_one w) two) xo)
  have gap : CountCoprime Q e o a x :=
    fun p hp pa px => cop p hp pa (cd_add w pa px ax)
  obtain ⟨g,hg,ag⟩ := cd_mul w ha hx
  obtain ⟨n,hn,gb⟩ := cd_mul w hg hb
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w gb (aq_live w ag na nx) nb)
  have point : AbcPoint Q e o a x b n r := ⟨ha,hx,na,nx,gap,ax,⟨g,ag,gb⟩,rad⟩
  obtain ⟨A,B,L,m,s,lift⟩ := abc_right_lift w point two odd
  have keep := lift
  obtain ⟨y,u,v,Z,I,J,t,_,_,_,_,_,ay,xy,ab,dt,aI,bJ,IJ,legs,_⟩ := lift
  obtain ⟨hu,hv,_,uu,vv,ZZ⟩ := legs
  have Ii := am_congr w aI aa am_refl am_refl
  have Jj := am_congr w bJ bb am_refl am_refl
  have Zz := (an_group w).single ((ag_rows w Ii Jj am_refl).mp IJ) ij
  have moved := abc_tri_lift_move w keep (am_congr w ZZ zz Zz Zz)
  have hit : AbcTriHeight Q e o K s := ⟨a,x,b,n,r,d,A,B,m,point,two,odd,moved⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := moved
  have hz := count_add w (count_mul w ha ha aa) (count_mul w hb hb bb) ij
  exact ⟨y,A,B,m,s,u,t,count_add w ha hb ay,ay,xy,ab,hit,out,v,dt,hu,hv,hz,uu,vv,zz⟩

/-- Coprime parameters with the first even have an odd gap in either
    order. Exchanging them preserves the sum, product and norm. -/
theorem abc_mirror_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (cop : CountCoprime Q e o a b)
    (even : CountDvd Q e o d a) (aa : am_mul Q e o a a i) (bb : am_mul Q e o b b j)
    (ij : IntrinsicSum Q i j z) (zz : am_mul Q e o z z K) :
    ∃ x y A B m s u t, rc_count Q e o x ∧ rc_count Q e o y ∧
      (IntrinsicSum Q a x b ∨ IntrinsicSum Q b x a) ∧ IntrinsicSum Q a b y ∧
      am_mul Q e o x y u ∧ am_mul Q e o a b t ∧ AbcTriHeight Q e o K s ∧
      AbcPoint Q e o A B K m s ∧
      (∃ v, am_mul Q e o d t v ∧ AbcLegs Q e o A B K u v z) := by
  have pd := abc_leg_two_prime w two
  have odd : ¬ CountDvd Q e o d b := fun db => pd.2.2.1 (cop d pd.1 even db)
  rcases rc_distance w ha hb with ⟨x,hx,ax|bx⟩
  · have gap : ¬ CountDvd Q e o d x := fun dx => odd (cd_add w even dx ax)
    obtain ⟨y,A,B,m,s,u,t,hy,ab,rest⟩ :=
      abc_mirror_ordered w two ha na hb nb cop hx ax gap aa bb ij zz
    exact ⟨x,y,A,B,m,s,u,t,hx,hy,.inl ax,ab,rest⟩
  have gap : ¬ CountDvd Q e o d x :=
    fun dx => odd (cd_diff w pd.1 hb dx even (an_swap w bx))
  have rev : CountCoprime Q e o b a := fun p hp pb pa => cop p hp pa pb
  obtain ⟨y,A,B,m,s,u,t,hy,ba,xy,prod,rest⟩ :=
    abc_mirror_ordered w two hb nb ha na rev hx bx gap bb aa (an_swap w ij) zz
  exact ⟨x,y,A,B,m,s,u,t,hx,hy,.inr bx,an_swap w ba,xy,aq_comm w prod (cd_axis w ha),rest⟩

#print axioms abc_mirror_ordered
#print axioms abc_mirror_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
