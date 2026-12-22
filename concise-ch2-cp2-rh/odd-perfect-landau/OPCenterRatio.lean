import OPFirstRatio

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

/-- Choose the input before testing agreement. If its two
    indicated centers lie within a factor b of one another,
    every successful center at this input agrees. -/
theorem op_center_ratio (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hb : rc_count Q e o b) :
    ∃ y p n r, rc_count Q e o y ∧ Smaller Q e o b y ∧ CountEven Q e o y ∧
      rc_count Q e o p ∧ Smaller Q e o y p ∧ rc_count Q e o n ∧ Smaller Q e o y n ∧
      am_mul Q e o p b r ∧
      (∀ j, Turn Q e o j → OPFirstRow Q e o j y p ∧ OPColumnReturn Q e j y n ∧
        OPSharedImage Q e o j y p p ∧ OPSharedImage Q e o j y n n) ∧
      (Smaller Q e o r n ∨ OPCenterAgreement Q e o y) := by
  obtain ⟨y,p,c,n,q,hy,sy,even,yy,ce,hp,yp,_,pq,first,cut⟩ := op_first_ratio w hb
  have hn := rc_succ (count_mul w hy hy yy) ce
  have yn := pairing_below w ce (count_square_bound w hy yy)
  obtain ⟨r,_,pb⟩ := cd_mul w hp.1 hb
  refine ⟨y,p,n,r,hy,sy,even,hp.1,yp,hn,yn,pb,?_,?_⟩
  · intro j hj
    exact ⟨first j hj,(op_column_return w hj hy yy ce n).mpr am_refl,
      (op_first_shared w hj hy even yy ce (first j hj)).1,
      (op_shared_image w hj hy even yy ce hn yn hn).mpr ⟨cd_self w hn,cd_self w hn⟩⟩
  rcases cut with bq|⟨np,_⟩
  · exact .inl (op_growth_three_scale w hp.1 hp.2.1 bq pb pq)
  have ny : ¬ SameRow Q y o := fun yo =>
    read_no_back w sy ⟨b,hb,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  exact .inr ((op_center_agreement w hi hy ny even yy ce).mpr
    ((op_first_row_whole w hi hy yy ce (first i hi)).mp ((op_column_return w hi hy yy ce p).mpr np)))

#print axioms op_center_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
