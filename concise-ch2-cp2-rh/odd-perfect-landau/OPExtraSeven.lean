import OPForcedSource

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

/-- A class-one prime dividing q+1 is a squared contributor.
    It cannot equal q since then it would divide the unit. -/
theorem op_extra_contributor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (profile : OPShortPowers Q e o n d t q)
    (hr : CountPrime Q e o r) (re : CongruentCount Q e o t r e)
    (qh : IntrinsicSum Q q e h) (rh : CountDvd Q e o r h) :
    OPContributor Q e o n t q r ∧ OPSupply Q e o n q r := by
  have supply := op_linear_supply w profile.1 profile.2.1 qh rh
  have rn := op_forced_divisor w two read perfect hr (op_class_exclusions w two three hr re).1 supply
  refine ⟨⟨hr,rn,?_,re⟩,supply⟩
  intro rq
  obtain ⟨v,hv,rv⟩ := cd_diff w hr.1 (count_one w)
    (cd_move w (cd_self w hr.1) am_refl rq) rh qh
  exact hr.2.2.1 (factor_one w hr.1 hv rv).1

/-- In the case q=13, the input three and the second contributor
    would both supply q. -/
theorem op_short_thirteen (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (thirteen : IntrinsicSum Q j e m)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (hr : CountPrime Q e o r) (re : CongruentCount Q e o t r e)
    (rm : Smaller Q e o r m) (qm : SameRow Q q m)
    (me : IntrinsicSum Q m e x) (rr : IntrinsicSum Q r r x)
    (tm : OPSupply Q e o n t m) : False := by
  have qx := (ag_rows w qm am_refl am_refl).mpr me
  have rx : CountDvd Q e o r x := ⟨d,rc_succ (count_one w) two,
    aq_comm w ((ri_double w two).mpr rr) (cd_axis w hr.1)⟩
  obtain ⟨left,qr⟩ := op_extra_contributor w two three read perfect profile hr re qx rx
  obtain ⟨b,right,rb⟩ := op_second_contributor w two three read perfect profile left
  obtain ⟨i',hi',_,ri⟩ := rm
  have qb : ¬ SameRow Q q b := fun eq => right.2.2.1 (am_rev eq)
  obtain ⟨bq,_⟩ := op_forced_source w two three four seven six twelve thirteen read odd perfect
    profile left right rb ⟨i',hi',ri⟩ qr qb
  obtain ⟨k,a,h,z,ht,tk,pow,scan,mz⟩ := tm
  have tq : OPSupply Q e o n t q := ⟨k,a,h,z,ht,tk,pow,scan,cd_move w mz (am_rev qm) am_refl⟩
  have tb := op_one_source w two read odd perfect profile.1 profile.2.1 tq bq
  exact (op_class_exclusions w two three right.1 right.2.2.2).2 tb

#print axioms op_extra_contributor
#print axioms op_short_thirteen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
