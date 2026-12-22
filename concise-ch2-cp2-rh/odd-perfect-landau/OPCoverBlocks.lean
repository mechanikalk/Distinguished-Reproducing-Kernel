import OPShortCover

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

/-- Pair equal factors of a positive power as they are adjoined.
    At most one factor remains unpaired. -/
theorem op_cover_blocks (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pow : rpow_at Q e o p i h) :
    ∃ a b, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ am_mul Q e o a a b ∧
      (SameRow Q h b ∨ am_mul Q e o p b h) := by
  refine rpow_induct pow (fun _ v => ∃ a b, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
    am_mul Q e o a a b ∧ (SameRow Q v b ∨ am_mul Q e o p b v)) ?_ ?_
  · exact fun _ _ _ ve => ⟨e,e,count_one w,am_one_live w,am_one_left,.inl ve⟩
  rintro _ _ v u _ ⟨a,b,ha,na,aa,vb|pb⟩ _ pv
  · exact ⟨a,b,ha,na,aa,.inr (am_move w pv am_refl vb am_refl)⟩
  obtain ⟨c,hc,pa⟩ := cd_mul w hp ha
  obtain ⟨d,_,pp⟩ := cd_mul w hp hp
  exact ⟨c,u,hc,aq_live w pa np na,aq_quad w pp aa pa pa (am_compose w pp pb pv),.inl am_refl⟩

theorem op_cover_square (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hn : rc_count Q e o n)
    (aa : am_mul Q e o a a b) (nn : am_mul Q e o n n s)
    (bs : Within Q e o b s) : Within Q e o a n := by
  apply (op_bound w ha hn).resolve_right
  intro low
  obtain ⟨v,hv,_,nv⟩ := id low
  obtain ⟨t,_,an⟩ := cd_mul w ha hn
  exact read_no_back w (op_growth_three_scale w ha na low an aa)
    (within_trans w bs (op_within_mul w hn ⟨v,hv,nv⟩ nn (aq_comm w an (cd_axis w hn))))

#print axioms op_cover_blocks
#print axioms op_cover_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
