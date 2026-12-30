import OPGapBalance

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

/-- Write h = gi with g the gcd of h and a. Scaling that gcd by a
    and then by g gives h dividing g², hence i dividing g. In reverse
    g² divides hq, so g divides iq. Scaling the unit gcd of h and q
    by i now gives g dividing i. -/
theorem op_gap_square_part (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hq : rc_count Q e o q) (ha : rc_count Q e o a)
    (aa : am_mul Q e o a a b) (prod : am_mul Q e o h q b)
    (cop : CountCoprime Q e o h q) :
    ∃ g, rc_count Q e o g ∧ am_mul Q e o g g h := by
  obtain ⟨g,hg,⟨i,hi,gi⟩,ga,scale⟩ := count_gcd w hh ha
  have ng : ¬ SameRow Q g o := fun go' => nh ((am_zero w gi).mpr (.inl go'))
  obtain ⟨x,_,ah⟩ := cd_mul w ha hh
  obtain ⟨y,_,ag⟩ := cd_mul w ha hg
  have hy := scale h a x b y hh ha ah aa ag
    ⟨a,ha,aq_comm w ah (cd_axis w hh)⟩ ⟨q,hq,prod⟩
  obtain ⟨z,_,gh⟩ := cd_mul w hg hh
  obtain ⟨t,_,gg⟩ := cd_mul w hg hg
  have ht := scale h g z y t hh hg gh (aq_comm w ag (cd_axis w hg)) gg
    ⟨g,hg,aq_comm w gh (cd_axis w hh)⟩ hy
  have ig := op_unscale w ng hi gi gg ht
  obtain ⟨u,_,iq⟩ := cd_mul w hi hq
  have gu := op_unscale w ng hg gg (op_reassociate w gi iq prod)
    (op_pair_dvd w hg ha ga ga gg aa)
  obtain ⟨l,hl,lh,lq,common⟩ := count_gcd w hh hq
  have il := am_move w (am_one_right w (cd_axis w hi)) am_refl (am_rev (cop l hl lh lq)) am_refl
  obtain ⟨v,_,ih⟩ := cd_mul w hi hh
  have gv := cd_trans w ⟨i,hi,gi⟩ ⟨i,hi,aq_comm w ih (cd_axis w hh)⟩
  have back := common g i v u i hg hi ih iq il gv gu
  exact ⟨g,hg,am_move w gi am_refl (cd_antisymm w ig back) am_refl⟩

#print axioms op_gap_square_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
