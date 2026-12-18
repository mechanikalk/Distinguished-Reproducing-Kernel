import RHDefectFrame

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

/-- Clear the product of the two real minors with the same denominator
    as the difference in minima. The minor product retains its sign. -/
theorem real_gap (w : rw_marked Q e o f M D P)
    (first : DefectScale Q e o t H) (second : DefectScale Q e o s J)
    (ra : am_star Q e o a a) (rb : am_star Q e o b b)
    (rc : am_star Q e o c c) (rd : am_star Q e o d d)
    (ab : am_mul Q e o a b h) (cd : am_mul Q e o c d k)
    (xx : hs_pair Q e o true a b a b i) (yy : hs_pair Q e o true c d c d j)
    (hk : am_mul Q e o H k j) (jh : am_mul Q e o J h i)
    (na : ¬ SameRow Q a o) (nc : ¬ SameRow Q c o) :
    ∃ g N m n z, IntrinsicSum Q t g s ∧ am_mul Q e o i j N ∧ ¬ SameRow Q N o ∧
      hp_minor Q e o a b c d m ∧ hp_minor Q e o a b d c n ∧
      am_mul Q e o g N z ∧ am_mul Q e o m n z := by
  obtain ⟨⟨_,_,aa,bb,x⟩,_⟩ := real_diagonal w ra rb xx
  obtain ⟨⟨_,_,cc,dd,y⟩,_⟩ := real_diagonal w rc rd yy
  have ni : ¬ SameRow Q i o := fun eq => na ((hs_anisotropic w).mp ((hs_zero w xx).mp eq)).1
  have nj : ¬ SameRow Q j o := fun eq => nc ((hs_anisotropic w).mp ((hs_zero w yy).mp eq)).1
  obtain ⟨N,ij,_⟩ := am_total w (hs_axis w xx) j
  obtain ⟨g,z,tg,gz,det⟩ := gap_minor w first second
    (am_closed w ab (ad_axis w bb)) (am_closed w cd (ad_axis w dd)) hk jh ij
  obtain ⟨m,left⟩ := hp_minor_total w (ad_axis w aa) (ad_axis w bb) c d
  obtain ⟨n,right⟩ := hp_minor_total w (ad_axis w aa) (ad_axis w bb) d c
  obtain ⟨_,mn,_⟩ := am_total w (hp_minor_axis w (ad_axis w cc) (ad_axis w dd) left) n
  have eq := hp_minor_unique w (exchanged_minor w left right aa bb cc dd ab cd x y mn) det
  exact ⟨g,N,m,n,z,tg,ij,aq_live w ij ni nj,left,right,gz,am_move w mn am_refl am_refl eq⟩

/-- For two real representatives the gap squared is the product of
    the quadrances to the direct and the exchanged second point. -/
theorem real_gap_product (w : rw_marked Q e o f M D P)
    (first : DefectScale Q e o t H) (second : DefectScale Q e o s J)
    (ra : am_star Q e o a a) (rb : am_star Q e o b b)
    (rc : am_star Q e o c c) (rd : am_star Q e o d d)
    (ab : am_mul Q e o a b h) (cd : am_mul Q e o c d k)
    (xx : hs_pair Q e o true a b a b i) (yy : hs_pair Q e o true c d c d j)
    (hk : am_mul Q e o H k j) (jh : am_mul Q e o J h i)
    (na : ¬ SameRow Q a o) (nc : ¬ SameRow Q c o) :
    ∃ g q u p v W, IntrinsicSum Q t g s ∧ hs_read Q e o true a b c d q u ∧
      hs_read Q e o true a b d c p v ∧ am_mul Q e o g g W ∧ am_mul Q e o q p W := by
  obtain ⟨g,N,m,n,z,tg,ij,live,left,right,gz,mn⟩ :=
    real_gap w first second ra rb rc rd ab cd xx yy hk jh na nc
  have nx : ¬ hs_pair Q e o true a b a b o := fun h => na ((hs_anisotropic w).mp h).1
  obtain ⟨q,u,direct⟩ := (hs_domain (x:=b) (y:=d) (sign:=true) w (am_star_axis w ra) (am_star_axis w rc)).mpr
    ⟨nx,fun h => nc ((hs_anisotropic w (x:=d)).mp h).1⟩
  obtain ⟨p,v,swapped⟩ := (hs_domain (x:=b) (y:=c) (sign:=true) w (am_star_axis w ra) (am_star_axis w rd)).mpr
    ⟨nx,fun h => nc ((hs_anisotropic w (x:=c)).mp h).2⟩
  obtain ⟨_,mm,_⟩ := am_total w (ad_axis w mn) m
  obtain ⟨_,nn,_⟩ := am_total w (hp_minor_axis w (am_star_axis w rd) (am_star_axis w rc) right) n
  have qa := real_quadrance w ra rb rc rd xx yy ij direct left mm
  have pb := real_quadrance w ra rb rd rc xx (real_diagonal w rc rd yy).2 ij swapped right nn
  obtain ⟨W,gg,qp⟩ := gap_square w (am_closed w ij (hs_axis w yy)) live gz mn mm nn qa pb
  exact ⟨g,q,u,p,v,W,tg,direct,swapped,gg,qp⟩

theorem gap_zero_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rt : Aligned Q e t) (tg : IntrinsicSum Q t g s)
    (gg : am_mul Q e o g g W) (qp : am_mul Q e o q p W) :
    s = t ↔ SameRow Q q o ∨ SameRow Q p o := by
  refine Iff.trans ?_ (am_zero w qp)
  constructor
  · intro eq
    subst s
    have zero := (an_group w).cancel tg ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2 am_refl
    exact (am_zero w gg).mpr (.inl zero)
  intro zero
  have go := ((am_zero w gg).mp zero).elim id id
  exact pin (rw_exact pin rt) (am_rev ((rc_add_zero w go).mp tg))

#print axioms real_gap
#print axioms real_gap_product
#print axioms gap_zero_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
