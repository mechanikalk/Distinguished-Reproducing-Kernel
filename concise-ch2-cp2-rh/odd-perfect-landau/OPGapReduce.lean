import OPGapTransport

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

/-- If k²=2uv+1 and k²=b²+2us with b positive, then s≤v.
    No subtraction is used in finding the preceding gap. -/
theorem op_gap_room (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hv : rc_count Q e o v) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hs : rc_count Q e o s) (uu : IntrinsicSum Q u u a)
    (bb : am_mul Q e o b b x) (as' : am_mul Q e o a s y) (xy : IntrinsicSum Q x y z)
    (uv : am_mul Q e o u v j) (jj : IntrinsicSum Q j j l) (le : IntrinsicSum Q l e z) :
    Within Q e o s v := by
  have ha := count_add w hu hu uu
  have na := aq_live w bb nb nb
  obtain ⟨i,hi,ie⟩ := (rc_cases (count_mul w hb hb bb)).resolve_left na
  obtain ⟨r,yr⟩ := (an_group w).reversible.toProbeSum.total y i
  have re := (rc_add_step w ie yr).mp (an_swap w xy)
  have yl : Within Q e o y l := ⟨i,hi,(ag_rows w am_refl am_refl (rc_injective w re le am_refl)).mp yr⟩
  obtain ⟨t,_,av⟩ := cd_mul w ha hv
  have tl := (an_group w).single (ad_right w (an_group w) uu uv uv av) jj
  have live : ¬ SameRow Q a o := fun ao => nu (ro_proper w (roc_nonnegative w hu)
    (roc_nonnegative w hu) ((ag_rows w am_refl am_refl ao).mp uu)).1
  exact (op_bound w hs hv).resolve_right (fun vs =>
    read_no_back w (op_growth_three_scale w ha live vs (am_move w av am_refl am_refl tl) as') yl)

/-- Reflecting the smaller gap produces a predecessor, including
    the case where its second gap is zero. -/
theorem op_gap_reduce (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hv : rc_count Q e o v)
    (hk : rc_count Q e o k) (bound : Within Q e o u v) (state : OPGapState Q e o u v k) :
    ∃ c b, rc_count Q e o c ∧ rc_count Q e o b ∧ Smaller Q e o b k ∧
      OPGapState Q e o u c b ∧ OPGapStep Q e o u c b v k := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,j,l,kk,uv,jj,le⟩ := id state
  obtain ⟨a,uu⟩ := plus u u
  obtain ⟨b,hb,nb,bk,side⟩ := op_gap_reflection w two hu nu hv hk bound kk uv jj le uu
  have alt : ∃ s, rc_count Q e o s ∧ ((IntrinsicSum Q a b k ∧ IntrinsicSum Q k b s) ∨
      (IntrinsicSum Q k b a ∧ IntrinsicSum Q b s k)) := by
    rcases side with ab|kb
    · obtain ⟨s,ks⟩ := plus k b
      exact ⟨s,count_add w hk hb ks,.inl ⟨ab,ks⟩⟩
    obtain ⟨s,hs,_,bs⟩ := bk
    exact ⟨s,hs,.inr ⟨kb,bs⟩⟩
  obtain ⟨s,hs,change⟩ := alt
  have ha := count_add w hu hu uu
  obtain ⟨x,_,bb⟩ := cd_mul w hb hb
  obtain ⟨y,_,as'⟩ := cd_mul w ha hs
  have xy := op_gap_delta w hb ha hs hk change bb as' kk
  obtain ⟨c,hc,sc⟩ := op_gap_room w hu nu hv hb nb hs uu bb as' xy uv jj le
  have step : OPGapStep Q e o u c b v k := ⟨a,s,uu,hs,an_swap w sc,change⟩
  exact ⟨c,b,hc,hb,bk,(op_gap_transport w hu hc hb hv hk step).mpr state,step⟩

#print axioms op_gap_room
#print axioms op_gap_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
