import OPTowerEight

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

/-- Index i labels the counts above j^i and at most j^(i+1).
    The first interval also contains the unit. -/
def OPTowerBucket (Q : X → X → Prop) (e o j x i : X) : Prop :=
  ∃ a b, rpow_at Q e o j i a ∧ am_mul Q e o j a b ∧
    (Smaller Q e o a x ∨ (SameRow Q i o ∧ SameRow Q x e)) ∧ Within Q e o x b

/-- Pass to the preceding power whenever it still covers x.
    At exponent zero this comparison forces x to be the unit. -/
theorem op_tower_bucket (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (pow : rpow_at Q e o j m v) (nm : ¬ SameRow Q m o) (bound : Within Q e o x v) :
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i m ∧ OPTowerBucket Q e o j x i := by
  refine rpow_induct pow (fun k y => (¬ SameRow Q k o) → Within Q e o x y →
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i k ∧ OPTowerBucket Q e o j x i)
    ?_ ?_ nm bound
  · exact fun _ _ ko _ nk _ => (nk ko).elim
  intro i k a b prior ih ik ja _ xb
  have hi := rpow_count prior
  have low : Smaller Q e o i k := ⟨e,count_one w,am_one_live w,ik⟩
  rcases op_bound w hx (op_period_power_count w hj prior) with xa|ax
  · rcases hs_row_cases w i o with io|ni
    · have ae := (rpow_zero_iff w (cd_axis w hj) io).mp prior
      have xe := count_bound_antisymm w
        (within_trans w xa ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩)
        (divisor_within w (count_one w) nx ⟨x,hx,am_one_left⟩)
      exact ⟨i,hi,low,a,b,prior,ja,.inr ⟨io,xe⟩,xb⟩
    obtain ⟨u,hu,⟨g,hg,_,ug⟩,label⟩ := ih ni xa
    exact ⟨u,hu,op_limit_strict w hu (rc_succ hi ik) ⟨g,hg,ug⟩ low,label⟩
  exact ⟨i,hi,low,a,b,prior,ja,.inl ax,xb⟩

/-- A strict separation y > jx prevents agreement of the labels.
    Equal exponent rows give the same lower power, at most x, so
    the upper power for y is at most jx. -/
theorem op_tower_bucket_unique (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (jx : am_mul Q e o j x v) (gap : Smaller Q e o v y)
    (left : OPTowerBucket Q e o j x i) (right : OPTowerBucket Q e o j y k)
    (eq : SameRow Q i k) : False := by
  obtain ⟨a,_,ia,_,low,_⟩ := left
  obtain ⟨b,c,kb,jb,_,yc⟩ := right
  have ax : Within Q e o a x := by
    rcases low with ⟨g,hg,_,ag⟩|⟨io,xe⟩
    · exact ⟨g,hg,ag⟩
    have ae := (rpow_zero_iff w (cd_axis w hj) io).mp ia
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ae (am_rev xe))⟩
  have ja := am_move w jb am_refl (am_rev (rpow_congr w ia kb am_refl eq)) am_refl
  exact read_no_back w gap (within_trans w yc (op_within_mul w hj ax ja jx))

#print axioms OPTowerBucket
#print axioms op_tower_bucket
#print axioms op_tower_bucket_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
