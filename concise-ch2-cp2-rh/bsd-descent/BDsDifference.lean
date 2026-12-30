import BDsTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A difference on the quotient is a difference of the full passes.
    At a multiple of p compare the rectangles through the larger endpoint. -/
theorem bds_diff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o H) (coeff : BOData Q e o G)
    (hp : CountPrime Q e o p) (rel : BSpDiff Q e o p F H) :
    BSpDiff Q e o p (BDsPass Q e o F G) (BDsPass Q e o H G) := by
  intro n u v z hn nn l shift r
  have src := bk_stride w data hp.1 hp.2.1
  have col := bl_cols w src coeff hn nn
  obtain ⟨s,mid⟩ := bo_exists w col (rc_null am_refl) hn
  have sv : SameRow Q s v := by
    rcases shift with ⟨q,hq,pq,prev⟩|⟨miss,vo⟩
    · have nq := fun qo => nn ((am_zero w pq).mpr (.inr qo))
      have qn := divisor_within w hq nn ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
      have cols := bl_cols w data coeff hq nq
      obtain ⟨t,line⟩ := bo_exists w cols (rc_null am_refl) hn
      refine am_trans (bo_forward w cols ?_ mid line) (bds_pad w data coeff hq nq qn prev line)
      rintro m i j hm nm ⟨a,b,ma,mb,ab⟩ other
      exact cols.2.2 m m i j hm nm am_refl
        ⟨a,b,ma,be_scan_hit w hp.1 hp.2.1 hm nm pq mb,ab⟩ other
    refine am_trans (bk_zero w ?_ mid) (am_rev vo)
    rintro m i hm nm ⟨a,b,ma,mb,ab⟩
    refine (am_zero w ab).mpr (.inr ?_)
    rcases mb with ⟨d,_,md,inner⟩|⟨_,bo⟩
    · rcases inner with ⟨c,hc,pc,_⟩|⟨_,bo⟩
      · obtain ⟨g,hg,mc⟩ := cd_mul w hm hc
        exact (miss ⟨g,hg,packet_commute w mc pc md⟩).elim
      exact bo
    exact bo
  refine (ag_rows w am_refl sv am_refl).mp
    (bsp_diff_scan (F:=fun m i => BLTerm Q e o F G m n i) w col
      (bl_cols w out coeff hn nn) ?_ l mid r)
  rintro m i j k hm nm ⟨a,b,ma,mb,ab⟩ ⟨c,d,mc,md,cd⟩ ⟨g,h,mg,mh,gh⟩
  have ac := coeff.2.2 m m c a hm nm am_refl mc ma
  have ag := coeff.2.2 m m g a hm nm am_refl mg ma
  refine ag_distrib w ?_ (am_move w gh ag am_refl am_refl)
    (am_move w cd ac am_refl am_refl) ab
  rcases mb with ⟨q,hq,mq,qb⟩|⟨miss,bo⟩
  · have nq := fun qo => nn ((am_zero w mq).mpr (.inr qo))
    obtain ⟨i',qi⟩ := src.1 q hq nq
    obtain ⟨k',qk⟩ := out.1 q hq nq
    have di := (bk_stride w src hm nm).2.2 n n d i' hn nn am_refl md (.inl ⟨q,hq,mq,qi⟩)
    have hk := (bk_stride w out hm nm).2.2 n n h k' hn nn am_refl mh (.inl ⟨q,hq,mq,qk⟩)
    exact (ag_rows w hk di am_refl).mpr (rel q b i' k' hq nq qb qi qk)
  have dz := (bk_stride w src hm nm).2.2 n n d o hn nn am_refl md (.inr ⟨miss,am_refl⟩)
  have hz := (bk_stride w out hm nm).2.2 n n h o hn nn am_refl mh (.inr ⟨miss,am_refl⟩)
  exact (rc_add_zero w dz).mpr (am_trans hz (am_rev bo))

#print axioms bds_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
