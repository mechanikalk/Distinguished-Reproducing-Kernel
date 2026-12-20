import OPBandTransfer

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

/-- The moving test is nonempty at unbounded endpoints exactly
    when the unit column has unbounded prime norms. A fixed input
    cannot witness the reverse implication at arbitrary endpoints. -/
theorem op_band_unbounded (w : rw_marked Q e o f M D P) :
    (∀ j, rc_count Q e o j → ∃ x b p, rc_count Q e o x ∧ Smaller Q e o j x ∧
      am_mul Q e o x x b ∧ IntrinsicSum Q b e p ∧ CountPrime Q e o p) ↔
    (∀ j, rc_count Q e o j → ∃ m v x b p, rc_count Q e o m ∧ Smaller Q e o j m ∧
      OPBandValue Q e o m v ∧ OPResidueBand Q e o m x ∧
      am_mul Q e o x x b ∧ IntrinsicSum Q b e p ∧ CongruentCount Q e o p v e) := by
  constructor
  · intro many j hj
    obtain ⟨x,b,p,hx,jx,xx,be,hp⟩ := many j hj
    have nx : ¬ SameRow Q x o := by
      intro xo
      obtain ⟨k,hk,nk,jk⟩ := id jx
      exact nk (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hk)
        ((ag_rows w am_refl am_refl xo).mp jk)).2
    obtain ⟨v,_,value⟩ := op_band_value w hx
    have same : Within Q e o x x := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    have xp := pairing_below w be (count_square_bound w hx xx)
    exact ⟨x,v,x,b,p,hx,jx,value,⟨hx,nx,same⟩,xx,be,
      (op_band_test w value hx nx same xx be).mpr ⟨xp,(count_image_prime w hp.1 hp.2.1).mp hp⟩⟩
  intro many j hj
  obtain ⟨t,ht,jj⟩ := cd_mul w hj hj
  obtain ⟨n,te⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨m,v,x,b,p,_,nm,value,⟨hx,nx,xm⟩,xx,be,hit⟩ := many n (rc_succ ht te)
  obtain ⟨mp,cover⟩ := (op_band_test w value hx nx xm xx be).mp hit
  have hb := count_mul w hx hx xx
  refine ⟨x,b,p,hx,?_,xx,be,(count_image_prime w (rc_succ hb be) (roc_live w hb be)).mpr cover⟩
  apply (op_bound w hx hj).resolve_left
  intro xj
  obtain ⟨u,_,xj'⟩ := cd_mul w hx hj
  have bt := within_trans w (op_within_mul w hx xj xx xj')
    (op_within_mul w hj xj (aq_comm w xj' (cd_axis w hj)) jj)
  have pn := (op_shift w (an_swap w be) (an_swap w te)).mpr bt
  obtain ⟨k,hk,_,nk⟩ := nm
  exact read_no_back w mp (within_trans w pn ⟨k,hk,nk⟩)

#print axioms op_band_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
