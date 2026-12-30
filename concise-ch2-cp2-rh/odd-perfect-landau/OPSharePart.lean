import OPShareJoin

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


/-- The part with a pure reading and one full power with a
    nonunit share of v. The zero placeholder is available only
    when v already has the unit row. -/
def OPSharePart (Q : X → X → Prop) (e o p k A m S v t : X) : Prop :=
  ∃ C h U i x r s, CountDvd Q e o C m ∧ DivisorRead Q e o C h U ∧
    CountDvd Q e o U A ∧ rpow_at Q e o p i U ∧ rc_count Q e o x ∧
    ((SameRow Q v e ∧ SameRow Q x o) ∨ OPShareSource Q e o p m v x) ∧
    am_mul Q e o t x r ∧ IntrinsicSum Q i r s ∧ Within Q e o k s ∧
    ∀ z d, IntrinsicSum Q m m z → IntrinsicSum Q C C d → Within Q e o S z → Within Q e o U d

/-- At the unit multiplier the entire remainder is pure. -/
theorem op_share_unit {A S : X} (w : rw_marked Q e o f M D P)
    (pow : rpow_at Q e o p k A) (base : DivisorRead Q e o m c S)
    (va : am_mul Q e o v A S) (ht : rc_count Q e o t) (ve : SameRow Q v e) :
    OPSharePart Q e o p k A m S v t := by
  have sa := am_congr w va am_one_left ve am_refl
  obtain ⟨hm,_,hs⟩ := count_read_counts w base.2
  have ko : IntrinsicSum Q k o k := (rc_add_zero w am_refl).mpr am_refl
  refine ⟨m,c,S,k,o,o,k,cd_self w hm,base,cd_move w (cd_self w hs) am_refl sa,
    rpow_move w pow am_refl am_refl (am_rev sa),rc_null am_refl,.inl ⟨ve,am_refl⟩,
    am_zero_right w (cd_axis w ht),ko,⟨o,rc_null am_refl,ko⟩,?_⟩
  intro z d mm dd low
  exact within_trans w low ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((an_group w).single mm dd)⟩

/-- Keep the greater of the exponent removed now and the one
    retained in the remainder. Both refer to full powers of m. -/
theorem op_share_pick {Y R : X} (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (qi : rpow_at Q e o q i Y) (hr : rc_count Q e o R)
    (yr : am_mul Q e o Y R m) (free : ¬ CountDvd Q e o q R)
    (uv : CountDvd Q e o u v) (hb : rc_count Q e o b) (hx : rc_count Q e o x)
    (now : OPShareSource Q e o p m v b)
    (rest : (SameRow Q u e ∧ SameRow Q x o) ∨ OPShareSource Q e o p R u x) :
    ∃ y, rc_count Q e o y ∧ OPShareSource Q e o p m v y ∧ Within Q e o x y ∧ Within Q e o b y := by
  rcases op_bound w hx hb with xb|⟨a,ha,na,ba⟩
  · exact ⟨b,hb,now,xb,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have src := rest.resolve_left fun unit => na (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w ha) ((ag_rows w am_refl am_refl unit.2).mp ba)).2
  exact ⟨x,hx,op_share_lift w hq qi hr yr free uv src,
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,a,ha,ba⟩

#print axioms OPSharePart
#print axioms op_share_unit
#print axioms op_share_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
