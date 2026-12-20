import AbcNormFresh
import AbcTwoHits
import AbcFreshLeg
import AbcTurnMeasure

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

/-- Dropping one copy of a factor already present does not change
    which prime images meet the product. -/
theorem abc_drop_copy (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hp : rc_count Q e o p)
    (dp : CountDvd Q e o d p) (mul : am_mul Q e o d p g)
    (rad : AbcRadical Q e o g s) : AbcRadical Q e o p s := by
  refine ⟨rad.1,?_⟩
  intro t ht
  constructor
  · intro st q hq nq cov qp
    exact (rad.2 t ht).mp st q hq nq cov
      (cd_trans w qp ⟨d,hd,aq_comm w mul (cd_axis w hp)⟩)
  intro test
  refine (rad.2 t ht).mpr ?_
  intro q hq nq cov qg
  have split := count_euclid w ((count_image_prime w hq nq).mpr cov) hd hp mul qg
  exact test q hq nq cov (split.elim (fun qd => cd_trans w qd dp) (fun qp => qp))

/-- The two new factors are disjoint from the original product and
    each other. Read both radicals before multiplying them. -/
def AbcNewFactors (Q : X → X → Prop) (e o n r l z s : X) : Prop :=
  CountCoprime Q e o n l ∧
  ∃ h p L Z R, am_mul Q e o n l h ∧ CountCoprime Q e o h z ∧
    am_mul Q e o h z p ∧ AbcRadical Q e o p s ∧
    AbcRadical Q e o l L ∧ AbcRadical Q e o z Z ∧
    am_mul Q e o r L R ∧ am_mul Q e o R Z s

theorem abc_new_factors (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d b) (plus : IntrinsicSum Q a c l)
    (bl : am_mul Q e o b l x) (ac : am_mul Q e o a c t) (dt : am_mul Q e o d t y)
    (out : AbcPoint Q e o i j k m s) (legs : AbcLegs Q e o i j k x y z) :
    AbcNewFactors Q e o n r l z s := by
  obtain ⟨hc,_,hn,nn,hr,_⟩ := abc_positive w point
  obtain ⟨_,nk,_⟩ := abc_positive w out
  have hl := count_add w point.1 hc plus
  have nl := abc_add_live w point.1 hc point.2.2.1 plus
  have hd := rc_succ (count_one w) two
  obtain ⟨h,hh,nh⟩ := cd_mul w hn hl
  have fresh := abc_fresh_leg w point two odd plus
  obtain ⟨last,v,xy,dv⟩ := abc_norm_fresh w point plus bl ac dt hd out legs nh
  obtain ⟨hx,hy,hz,xx,yy,zz⟩ := legs
  have nz : ¬ SameRow Q z o := fun zo => nk ((am_zero w zz).mpr (.inl zo))
  obtain ⟨p,hp,hp'⟩ := cd_mul w hh hz
  obtain ⟨g,hg,vz⟩ := cd_mul w (count_mul w hx hy xy) hz
  have dg := aq_comm w (am_compose w (aq_comm w hp' (cd_axis w hz))
    (aq_comm w dv (cd_axis w hh)) (aq_comm w vz (cd_axis w hz))) (cd_axis w hd)
  have dp := cd_trans w (cd_trans w (abc_two_hits w point two)
    (show CountDvd Q e o n h from ⟨l,hl,nh⟩)) (show CountDvd Q e o h p from ⟨z,hz,hp'⟩)
  obtain ⟨_,_,_,_,_,_,⟨_,ij,prod⟩,rad⟩ := out
  have gg := aq_quad w (aq_quad w xx yy xy xy ij) zz vz vz prod
  have ps := abc_drop_copy w hd hp dp dg (abc_root_radical w hg gg rad)
  obtain ⟨L,lL⟩ := abc_radical_exists w hl nl
  obtain ⟨Z,zZ⟩ := abc_radical_exists w hz nz
  obtain ⟨R,hR,rL⟩ := cd_mul w hr lL.1
  obtain ⟨S,_,RZ⟩ := cd_mul w hR zZ.1
  have hrad := abc_radical_mul w hn nn hl nl fresh nh point.2.2.2.2.2.2.2 lL rL
  have prad := abc_radical_mul w hh (aq_live w nh nn nl) hz nz last hp' hrad zZ RZ
  exact ⟨fresh,h,p,L,Z,R,nh,last,hp',ps,lL,zZ,rL,
    am_move w RZ am_refl am_refl (abc_radical_unique w prad ps am_refl)⟩

theorem abc_new_divisor (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hl : rc_count Q e o l) (hz : rc_count Q e o z)
    (factors : AbcNewFactors Q e o n r l z s)
    (rl : am_mul Q e o r l u) (uz : am_mul Q e o u z g) : CountDvd Q e o s g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lL,zZ,rL,RZ⟩ := factors
  have Ll := (lL.2 l hl).mpr (fun _ _ _ _ hit => hit)
  have Zz := (zZ.2 z hz).mpr (fun _ _ _ _ hit => hit)
  exact abc_dvd_product w (abc_dvd_product w (cd_self w hr) Ll rL rl) Zz RZ uz

#print axioms abc_drop_copy
#print axioms AbcNewFactors
#print axioms abc_new_factors
#print axioms abc_new_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
