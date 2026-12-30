import BMdReturn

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

/-- In the mean identity the boundary still carries the original
    clearing l. The larger allowance d used for the main term also
    bounds that boundary since l ≤ d. -/
theorem bws_upper_end (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l)
    (hd : rc_count Q e o d) (ld : Within Q e o l d)
    (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c)
    (two : IntrinsicSum Q e e i) (hm : rc_count Q e o m) (im : am_mul Q e o i m k)
    (ha : Whole Q e o a) (ma : am_mul Q e o m a r₁)
    (ca : am_mul Q e o c a v) (cu : am_mul Q e o c u y) (lx : am_mul Q e o l x z)
    (yz : IntrinsicSum Q y z v)
    (nn : am_mul Q e o n n s) (dn : am_mul Q e o d n r)
    (ku : am_mul Q e o k u t) (kx : am_mul Q e o k x g)
    (lead : Box Q e o t r) (endpt : Box Q e o g s) : Box Q e o r₁ r := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hk := count_mul w (rc_succ (count_one w) two) hm im
  have hc := rc_succ (rc_succ hn nb) bc
  have hr := count_mul w hd hn dn
  have hs := count_mul w hn hn nn
  obtain ⟨R,_,cr⟩ := cd_mul w hc hr
  obtain ⟨P,_,ls⟩ := cd_mul w hl hs
  obtain ⟨T,_,ds⟩ := cd_mul w hd hs
  have nc := within_trans w (show Within Q e o n b from ⟨e,count_one w,nb⟩)
    (show Within Q e o b c from ⟨e,count_one w,bc⟩)
  have PT := be_mono w hs ld (aq_comm w ls (cd_axis w hs)) (aq_comm w ds (cd_axis w hs))
  have TR := be_mono w hr nc (aq_comm w (packet_commute w dn nn ds) (cd_axis w hr))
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
    (be_extent w (within_trans w PT TR)
      (bq_box_mul w (be_self w hl) endpt (packet_commute w kx lx kz) ls))
    (ag_distrib w yz ky kz kv) RR
  exact bb_middle_half w two hm im ha hr ma ka (fun j rj =>
    be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((an_group w).single rr rj)⟩
      (be_drop w hc (roc_live w (rc_succ hn nb) bc)
        (count_add w hr hr rr) (whole_mul w (.inl hk) ha ka)
        (packet_commute w ka ca kv) cw big))

#print axioms bws_upper_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
