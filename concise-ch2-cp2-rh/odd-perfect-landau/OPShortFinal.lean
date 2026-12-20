import OPExtraSeven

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

/-- If thirteen has exponent two, its reading forces sixty-one.
    The latter cannot be exceptional since that would duplicate
    the other square's contribution. The only possible second
    contributor is therefore sixty-one itself. -/
theorem op_short_sixty_one (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (left : OPContributor Q e o n t q m) (right : OPContributor Q e o n t q p)
    (mp : ¬ SameRow Q m p) (pq : OPSupply Q e o n p q)
    (hb : CountPrime Q e o b) (be : CongruentCount Q e o t b e)
    (mb : Smaller Q e o m b)
    (me : IntrinsicSum Q m e x) (mx : am_mul Q e o m x y)
    (ye : IntrinsicSum Q y e z) (tb : am_mul Q e o t b z) :
    SameRow Q b p := by
  have ht := count_prime_three w two three
  have td := profile.2.2.2.2 m left.1 left.2.1 left.2.2.1
  have bz : CountDvd Q e o b z := ⟨t,ht.1,aq_comm w tb (cd_axis w hb.1)⟩
  have fromM := op_square_supply w two left.1 td me mx ye bz
  have bn := op_forced_divisor w two read perfect hb (op_class_exclusions w two three hb be).1 fromM
  have bq : ¬ SameRow Q b q := by
    intro same
    have mq := op_square_supply w two left.1 td me mx ye (cd_move w bz same am_refl)
    exact mp (op_one_source w two read odd perfect profile.1 profile.2.1 mq pq)
  exact (op_only_two w two three read odd perfect profile left right mp
    (show OPContributor Q e o n t q b from ⟨hb,bn,bq,be⟩)).resolve_left
      (fun same => read_no_back w mb ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr same⟩)

/-- The remaining case forces a factor of seven in q+1. This gives
    a third contributor, strictly below both of the other two. -/
theorem op_short_last (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (thirteen : IntrinsicSum Q j e m)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (hr : CountPrime Q e o r) (re : CongruentCount Q e o t r e)
    (hb : CountPrime Q e o b) (be : CongruentCount Q e o t b e)
    (rm : Smaller Q e o r m) (mb : Smaller Q e o m b)
    (left : OPContributor Q e o n t q m) (tm : OPSupply Q e o n t m)
    (values : ∃ x y z, IntrinsicSum Q m e x ∧ IntrinsicSum Q r r x ∧
      am_mul Q e o m x y ∧ IntrinsicSum Q y e z ∧ am_mul Q e o t b z)
    (last : ∃ x y z u g h, rc_count Q e o u ∧ IntrinsicSum Q b e x ∧
      am_mul Q e o b x y ∧ IntrinsicSum Q y e z ∧ am_mul Q e o t g z ∧
      am_mul Q e o m u g ∧ IntrinsicSum Q u e h ∧ CountDvd Q e o r h) : False := by
  obtain ⟨p,right,mp⟩ := op_second_contributor w two three read perfect profile left
  have tp := (op_class_exclusions w two three right.1 right.2.2.2).2
  have self : Within Q e o m m := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨pq,forced⟩ := op_forced_source w two three four seven six twelve thirteen read odd
    perfect profile left right mp self tm tp
  obtain ⟨x,y,z,me,_,mx,ye,tb⟩ := values
  have bp := op_short_sixty_one w two three read odd perfect profile left right mp pq hb be mb
    me mx ye tb
  obtain ⟨a,v,h,u,g,k,hu,ba,mul,ve,tg,mu,ue,rk⟩ := last
  have uq := forced a v h g u ((ag_rows w bp am_refl am_refl).mp ba)
    (am_move w mul bp am_refl am_refl) ve tg mu hu
  have qk := (ag_rows w uq am_refl am_refl).mp ue
  have extra := (op_extra_contributor w two three read perfect profile hr re qk rk).1
  have diff : ¬ SameRow Q r m := fun same => read_no_back w rm
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩
  have rp := (op_only_two w two three read odd perfect profile left right mp extra).resolve_left diff
  obtain ⟨i',hi',_,ri⟩ := rm
  exact read_no_back w mb ⟨i',hi',(ag_rows w (am_trans rp (am_rev bp)) am_refl am_refl).mp ri⟩

#print axioms op_short_sixty_one
#print axioms op_short_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
