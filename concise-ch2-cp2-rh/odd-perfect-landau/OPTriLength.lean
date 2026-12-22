import OPTriIndex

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

/-- A longer reading at a multiple of the length must introduce
    a new prime if it is odd. Otherwise the ratio divides the
    length multiplier, contrary to growth of the same power. -/
theorem op_tri_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (hq : CountPrime Q e o q)
    (short : rpow_at Q e o q i r) (left : DivisorRead Q e o r h t)
    (long : rpow_at Q e o q j s) (right : DivisorRead Q e o s c a)
    (il : IntrinsicSum Q i e l) (jm : IntrinsicSum Q j e m)
    (lm : CountDvd Q e o l m) (pt : CountDvd Q e o p t)
    (rule : ∀ g, CountPrime Q e o g → CountDvd Q e o g a →
      (¬ CountDvd Q e o d g) ∧ CountDvd Q e o g t) : SameRow Q j i := by
  obtain ⟨b,hb,tb⟩ := op_length_dvd w hq short left long right il jm lm
  obtain ⟨hr,_,ht⟩ := count_read_counts w left.2
  obtain ⟨hs,_,ha⟩ := count_read_counts w right.2
  have nt := (divisor_prefix_live w hr left.2 left.1).2
  have na := (divisor_prefix_live w hs right.2 right.1).2
  have nb : ¬ SameRow Q b o := fun bo => na ((am_zero w tb).mpr (.inr bo))
  obtain ⟨n,hn,ln⟩ := lm
  have nn : ¬ SameRow Q n o := fun no =>
    roc_live w (rpow_count long) jm ((am_zero w ln).mpr (.inr no))
  obtain ⟨u,hu,ue⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nu : ¬ SameRow Q u o := fun uo =>
    hq.2.2.1 (am_rev ((rc_add_zero w uo).mp (an_swap w ue)))
  obtain ⟨x,hx,qr⟩ := cd_mul w hq.1 hr
  obtain ⟨v,_,qs⟩ := cd_mul w hq.1 hs
  obtain ⟨y,hy,ut⟩ := cd_mul w hu ht
  obtain ⟨z,_,ua⟩ := cd_mul w hu ha
  have ey := an_swap w (op_geometric w hq short left ue qr ut)
  have ez := an_swap w (op_geometric w hq long right ue qs ua)
  obtain ⟨v',_,xv,_⟩ := rpow_total w (cd_axis w hx) hn
  have qv := op_iterated_power w (rpow_succ short il qr) xv ln
  have eq := rpow_congr w qv (rpow_succ long jm qs) am_refl am_refl
  have xn := rpow_move w xv am_refl am_refl eq
  have ny := aq_live w ut nu nt
  have yb := am_compose w ut tb ua
  have ty : CountDvd Q e o t y := ⟨u,hu,aq_comm w ut (cd_axis w ht)⟩
  have bn : CountDvd Q e o b n := by
    apply op_tri_index w two hy ny ey xn nn hb nb yb ez
    intro g hg gb
    obtain ⟨odd,gt⟩ := rule g hg (cd_trans w gb ⟨t,ht,aq_comm w tb (cd_axis w hb)⟩)
    exact ⟨odd,cd_trans w gt ty⟩
  have ne := op_donor_three_bound w hp hy ny (cd_trans w pt ty) ey xn nn yb ez
    (divisor_within w hb nn bn)
  have ml := am_congr w ln (am_one_right w (ad_axis w ln)) am_refl ne
  exact rc_injective w jm il ml

#print axioms op_tri_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
