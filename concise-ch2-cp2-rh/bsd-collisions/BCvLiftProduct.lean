import BCvLiftPrime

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

/-- The product of the two estimates has multiplier (d+1)j.
    Its excess over d(j+1) is exactly the given gap from d to j. -/
theorem bcv_lift_product (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (hj : rc_count Q e o j) (dj : Within Q e o d j) (jk : IntrinsicSum Q j e k)
    (hn : rc_count Q e o n) (hx : Whole Q e o x)
    (mq : am_mul Q e o m q n) (ab : am_mul Q e o a b x)
    (sa : am_mul Q e o s a u) (jb : am_mul Q e o j b v)
    (dm : am_mul Q e o d m l) (dq : am_mul Q e o d q z)
    (left : Box Q e o u l) (right : Box Q e o v z)
    (kx : am_mul Q e o k x y) (dn : am_mul Q e o d n r) : Box Q e o y r := by
  have hs := rc_succ hd ds
  have hk := rc_succ hj jk
  have nj : ¬ SameRow Q j o := by
    obtain ⟨a,ha,da⟩ := dj
    intro jo
    exact nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl jo).mp da)).1
  obtain ⟨t,ht,sj⟩ := cd_mul w hs hj
  have nt := aq_live w sj (roc_live w hd ds) nj
  obtain ⟨_,_,kd⟩ := cd_mul w hk hd
  obtain ⟨_,_,jd⟩ := cd_mul w hj hd
  obtain ⟨_,_,dd⟩ := cd_mul w hd hd
  have low := ad_right w (an_group w) jk jd am_one_left kd
  have high := ad_right w (an_group w) ds (aq_comm w jd (cd_axis w hd)) am_one_left sj
  have room := bds_harmonic_add w (bo_inside w) dj low high
  refine bop_shrink w ht nt (count_one w) (am_one_live w) hk (count_mul w hd hn dn) hd hx
    (am_one_right w (cd_axis w ht)) (am_one_right w (cd_axis w hk)) kd room ?_ kx
  intro i c tx rd
  exact bq_box_mul w left right (aq_quad w sj ab sa jb tx)
    (aq_quad w dd mq dm dq (am_compose w dd dn (aq_comm w rd (cd_axis w hd))))

#print axioms bcv_lift_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
