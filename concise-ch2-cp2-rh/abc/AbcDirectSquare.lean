import AbcDirectCommon

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n r x y z m s q U v W : X}

/-- For an odd gap the degree two multiplier supplies the whole
    probe through two, since every prime in that range agrees with two. -/
theorem abc_direct_square (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d b) (data : AbcDirectData Q e o a b c d x y z m s q U) :
    AbcDirectProbe Q e o a b c n d U := by
  have hd := abc_leg_two_prime w two
  have hU := data.1.2.2.2.1
  obtain ⟨T,probe,union,_,_,_,common⟩ := abc_direct_identify w base hd.1
  have TU : CountDvd Q e o T U := by
    refine common d x y z m s q U hd.2.1 data ?_
    intro i hi _ low
    rcases odd_upper w two low with ie|same
    · obtain ⟨j,hj,ji⟩ := (rc_cases hi.1).resolve_left hi.2.1
      exact (hi.2.2.1 (count_bound_antisymm w ie ⟨j,hj,an_swap w ji⟩)).elim
    exact cd_move w (cd_self w hi.1) am_refl same
  have UT := (union.2 T union.1).mp (cd_self w union.1) U hU
    ⟨d,x,y,z,m,s,q,U,hd,odd,abc_within_self w d,data,cd_self w hU⟩
  refine ⟨hU,fun Uo => probe.2.1 (am_trans (cd_antisymm w TU UT) Uo),?_⟩
  intro p j A B l C G hp nj pj pA hl lp al cl
  exact Iff.trans ⟨fun AU => cd_trans w AU UT,fun AT => cd_trans w AT TU⟩
    (probe.2.2 p j A B l C G hp nj pj pA hl lp al cl)

/-- When the quotient is a square, every prime of q divides its root.
    Cancelling the radical in rad(q) v ∣ q gives v ∣ U, hence q ∣ U². -/
theorem abc_direct_dense (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d b) (data : AbcDirectData Q e o a b c d x y z m s q U)
    (hv : rc_count Q e o v) (vv : am_mul Q e o v v q) (UU : am_mul Q e o U U W) :
    CountDvd Q e o q W := by
  obtain ⟨B,rad,_,BU⟩ := (abc_direct_reading w base (abc_leg_two_prime w two) odd data).2.1
  obtain ⟨_,out,_,bq⟩ := data
  have nq := fun qo => out.2.2.2.1 ((am_zero w bq).mpr (.inr qo))
  have nB := fun Bo => nq ((am_zero w BU).mpr (.inl Bo))
  have Bv : CountDvd Q e o B v := by
    refine (rad.2 v hv).mpr ?_
    intro p hp np cover pq
    have prime := (count_image_prime w hp np).mpr cover
    exact (count_euclid w prime hv hv vv pq).elim (fun hit => hit) (fun hit => hit)
  obtain ⟨J,_,prod⟩ := cd_mul w rad.1 hv
  have vU := abc_dvd_cancel w nB prod BU (abc_dvd_product w Bv (cd_self w hv) prod vv) hv
  exact abc_dvd_product w vU vU vv UU

#print axioms abc_direct_square
#print axioms abc_direct_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
