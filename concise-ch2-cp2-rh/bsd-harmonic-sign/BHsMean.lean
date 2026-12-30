import BCeReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

variable {L₁ K₁ : X}

/-- Bound the boundary term with its own factor d. The equality
    l (d n²) = n ((d l) n) keeps the same scale on both terms. -/
theorem bhs_end (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (hd : rc_count Q e o d)
    (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c)
    (two : IntrinsicSum Q e e i) (hm : rc_count Q e o m) (im : am_mul Q e o i m k)
    (ha : Whole Q e o a) (ma : am_mul Q e o m a r₁)
    (ca : am_mul Q e o c a v) (cu : am_mul Q e o c u y) (lx : am_mul Q e o l x z)
    (yz : IntrinsicSum Q y z v)
    (dl : am_mul Q e o d l L₁) (ln : am_mul Q e o L₁ n r)
    (ku : am_mul Q e o k u t) (lead : Box Q e o t r)
    (bound : BEBox Q e o k d n x) : Box Q e o r₁ r := by
  obtain ⟨g,s,h,kx,nn,ds,endpt⟩ := bound
  have plus := (an_group w).reversible.toProbeSum.total
  have hk := count_mul w (rc_succ (count_one w) two) hm im
  have hc := rc_succ (rc_succ hn nb) bc
  have hr := count_mul w (count_mul w hd hl dl) hn ln
  obtain ⟨R,_,cr⟩ := cd_mul w hc hr
  obtain ⟨P₁,_,lh⟩ := cd_mul w hl (count_mul w hd (count_mul w hn hn nn) ds)
  have ls := am_compose w (aq_comm w dl (cd_axis w hl)) ds lh
  have nc := within_trans w (show Within Q e o n b from ⟨e,count_one w,nb⟩)
    (show Within Q e o b c from ⟨e,count_one w,bc⟩)
  have PR := be_mono w hr nc (aq_comm w (packet_commute w ln nn ls) (cd_axis w hr))
    (aq_comm w cr (cd_axis w hr))
  obtain ⟨Y,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨Z,kz,_⟩ := am_total w (cd_axis w hk) z
  obtain ⟨V,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨U,ka,_⟩ := am_total w (cd_axis w hk) a
  obtain ⟨W,RR⟩ := plus R R
  obtain ⟨w₁,rr⟩ := plus r r
  obtain ⟨w₂,ctr,_⟩ := am_total w (cd_axis w hc) w₁
  have cw := am_move w ctr am_refl am_refl ((an_group w).single (ag_distrib w rr cr cr ctr) RR)
  have big := be_plus w (bq_box_mul w (be_self w hc) lead (packet_commute w ku cu ky) cr)
    (be_extent w PR (bq_box_mul w (be_self w hl) endpt (packet_commute w kx lx kz) lh))
    (ag_distrib w yz ky kz kv) RR
  exact bb_middle_half w two hm im ha hr ma ka (fun j rj =>
    be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((an_group w).single rr rj)⟩
      (be_drop w hc (roc_live w (rc_succ hn nb) bc)
        (count_add w hr hr rr) (whole_mul w (.inl hk) ha ka)
        (packet_commute w ka ca kv) cw big))

/-- At a fixed positive endpoint, enlarge the clearing count to read
    the mass. Cancel only that enlargement, leaving d unchanged. -/
theorem bhs_mean (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p)
    (im : am_mul Q e o i m k) (pk : am_mul Q e o p k K₁)
    (bound : ∀ x, BOTotal Q e o G n x → BEBox Q e o k d n x)
    (small : ∀ l s V Z, rc_count Q e o l → ¬ SameRow Q l o → BCnCovers Q e o n l →
      BOScan Q e o (BCnPart Q e o G l) o n s → am_mul Q e o K₁ s V →
      am_mul Q e o d l Z → Box Q e o V Z)
    (hL : rc_count Q e o L₁) (nL : ¬ SameRow Q L₁ o)
    (mean : BOTotal Q e o (BSpSlice Q e o G L₁) n a)
    (ma : am_mul Q e o m a x) (dL : am_mul Q e o d L₁ b)
    (bn : am_mul Q e o b n y) : Box Q e o x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hi := rc_succ (count_one w) two
  have hk := count_mul w hi hm im
  have hK := count_mul w (count_mul w hi hi four) hk pk
  obtain ⟨Q₁,hQ,nQ,covered⟩ := bcn_mass_cover w hn
  obtain ⟨l,hl,ql⟩ := cd_mul w hQ hL
  obtain ⟨A,qa,_⟩ := am_total w (cd_axis w hQ) a
  obtain ⟨ha,read⟩ := bcn_enlarge w data hn hL hQ ql mean qa
  have cover := bcn_enlarge_cover w hQ hL ql covered
  obtain ⟨s,mass⟩ := bcn_mass_read w data hn cover
  obtain ⟨B,nB⟩ := plus n e
  obtain ⟨c,Bc⟩ := plus B e
  have hB := rc_succ hn nB
  have hc := rc_succ hB Bc
  obtain ⟨t,ss⟩ := plus s s
  obtain ⟨u,bt,_⟩ := am_total w (cd_axis w hB) t
  obtain ⟨v,ca,_⟩ := am_total w (cd_axis w hc) A
  obtain ⟨Y,cu,_⟩ := am_total w (cd_axis w hc) u
  obtain ⟨X₁,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨z,lx,_⟩ := am_total w (cd_axis w hl) X₁
  have yz := bcn_mean w data hn nz hl mass read total nB Bc ss bt ca cu lx
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨V,Ks,_⟩ := am_total w (cd_axis w hK) s
  obtain ⟨Z,hZ,dl⟩ := cd_mul w hd hl
  obtain ⟨r,_,ln⟩ := cd_mul w hZ hn
  have lead := bcn_lead w two four hn nz nB hZ hk pk (bcn_whole w data mass) ss bt ku Ks ln
    (small l s V Z hl (aq_live w ql nQ nL) cover mass Ks dl)
  obtain ⟨P₁,mA,_⟩ := am_total w (cd_axis w hm) A
  exact be_drop w hQ nQ (count_mul w (count_mul w hd hL dL) hn bn) (whole_mul w (.inl hm) ha ma)
    (packet_commute w ma qa mA) (bhc_assoc w (packet_commute w dL ql dl) bn ln)
    (bhs_end w hn hl hd nB Bc two hm im (whole_mul w (.inl hQ) ha qa) mA ca cu lx yz
      dl ln ku lead (bound X₁ total))

#print axioms bhs_end
#print axioms bhs_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
