import BWArithmetic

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Can a return give this point, possibly after exchanging the
    two positions? This test asks for actual points on the opposite cubic. -/
def BWCover (Q : X → X → Prop) (e o d c j k A J x y : X) : Prop :=
  BWFrom Q e o d j k A J x y ∨
    ∃ z Y R S, BJPoint Q e o c z Y ∧ IntrinsicSum Q x d R ∧
      IntrinsicSum Q z d S ∧ am_mul Q e o R S J ∧ BWFrom Q e o d j k A J z Y

theorem bw_cover (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (law : BWArithmetic Q e o n q a j k d c u A J E F)
    (pt : BJPoint Q e o c x y) (xr : IntrinsicSum Q x d R) (nr : ¬ SameRow Q R o) :
    BWCover Q e o d c j k A J x y ↔ BNBase Q e o q R := by
  obtain ⟨_,⟨z,Y,S,other,zs,rs,base⟩,_⟩ := law.2.2.1 x y R pt xr nr
  constructor
  · rintro (direct|⟨b,v,r,s,second,xt,bs,prod,back⟩)
    · exact base.mpr (.inl direct)
    have eq := (an_group w).single xt xr
    exact (bw_left w two en nn jn hd cube qd Ad aa he jf hJ nJ pt xr second bs
      (am_move w prod eq am_refl am_refl)).mpr (.inr back)
  intro yes
  rcases base.mp yes with first|second
  · exact .inl first
  exact .inr ⟨z,Y,R,S,other,xr,zs,rs,second⟩

/-- On a line with all three distances live, agreement of the
    inputs is the coverage test on the remaining position. -/
theorem bw_product (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o) (nW : ¬ SameRow Q W o)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (out : BJPoint Q e o c z Y) (third : BJThird Q e o d x U y V z)
    (xr : IntrinsicSum Q x d r) (ys : IntrinsicSum Q y d s) (zt : IntrinsicSum Q z d t)
    (nr : ¬ SameRow Q r o) (ns : ¬ SameRow Q s o) (nt : ¬ SameRow Q t o)
    (rs : am_mul Q e o r s b) :
    BNBase Q e o q b ↔ BNBase Q e o q t := by
  have prime := count_prime_three w two (an_swap w en)
  have law : BNLaw Q e o (BNBase Q e o q) :=
    bn_lift w (bn_square w) (zr_whole w (.inl prime.1)) prime.2.1
  have hd := zr_neg w anchor.1 Wd
  have ht := zr_add w out.1 hd zt
  have hb := zr_mul w (zr_add w pt.1 hd xr) (zr_add w other.1 hd ys) rs
  obtain ⟨_,st,_⟩ := am_total w (zr_axis w (zr_add w other.1 hd ys)) t
  obtain ⟨⟨a,ra,sq⟩,_⟩ := bn_third w two en Wd anchor pt other xr ys zt nW third st
  have bt := am_compose w rs st ra
  exact ⟨fun hit => (law.2 _ _ _ hb (aq_live w rs nr ns) hit bt).mpr (law.1 a sq),
    fun hit => (law.2 _ _ _ ht nt hit (aq_comm w bt (zr_axis w ht))).mpr (law.1 a sq)⟩

#print axioms BWCover
#print axioms bw_cover
#print axioms bw_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
